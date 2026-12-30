import Gln.GaussianModel.RankTwo.Square.Reciprocity.TaylorSeries
import Gln.GaussianModel.RankTwo.Square.Reciprocity.ModeratePoints
import Gln.GaussianModel.RankTwo.Square.Kernels.ShortStripEnergy

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lattices Lin.Sub Filter Topology Set Real MeasureTheory
open Planes (Coordinate power)
open Points.Levels (LevelConstantPair scaledGraph Reciprocal)
open Maass.Reduction.ValuationRanks.Valuations (Numbers ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {Θ : Integers.Theta L}
  {T : Set Site} {H c C ε θ γ h : ℝ} {ξ : Posn} {Z : L.Sub ι} {Z' : RayPrime → L.Sub ι}

theorem twins_image_perm (z : LevelConstantPair W Θ T H Z Z') (ϖ : Equiv.Perm Site) : LevelConstantPair W Θ (ϖ '' T) H (perm ϖ Z) fun p => perm ϖ (Z' p) where
  countable := z.countable.image _
  bdl := by simpa using z.bdl
  isBundleCondition := by simpa using z.isBundleCondition
  ht_le := (ht_perm _ z.bdl).trans_le z.ht_le
  congruent p _ := by simpa using z.congruent p
  tests p _ _ X m o := by
    obtain ⟨X, rfl⟩ : ∃ Y, perm ϖ Y = X := ⟨perm ϖ⁻¹ X, by simp⟩
    have m : Θ.field X := by simpa using Θ.field.perm_mem ϖ⁻¹ m
    simpa only [(Θ.tr _).map_perm ϖ m, ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq] using z.tests p m (by simpa [on_perm] using o)

theorem exists_emb (z : LevelConstantPair W Θ T H Z Z') : ∃ (P : Class L) (σ : PrimePlace L → PartialRankEmbedding P L), P Z ∧ (∀ x, σ x Z = Z' x.1) ∧
    ∀ X : L.Sub Unit, Θ.field X → On Tᶜ X → P X ∧ ∀ x, σ x X = frob Θ x X := by
  choose σ old new using fun x : PrimePlace L => (SameRanks.of_pi (C := Θ.field.toClass ⊓ On Tᶜ) (φ := (frob Θ x).restrict fun _ _ _ => And.left)
    (A := fun _ : Unit => Z) (A' := fun _ => Z' x.1) fun _ _ _ m => z.tests x.1 m.1 m.2).exists_adjoin
  exact ⟨_, σ, Class.adjoin_self _ (fun _ : Unit => Z) (), fun x => new x (), fun X m o => ⟨Class.le_adjoin _ _ ⟨m, o⟩, fun x => old x ⟨m, o⟩⟩⟩

omit [Sheaves L] [Places L] in
theorem exists_perm_disjoint_sites {S A : Set Site} (s : S.Countable) (a : A.Countable) (d : Disjoint S A) (t : T.Countable) (e : Disjoint S T) (Z : L.Sub ι)
    (Z' : RayPrime → L.Sub ι) : ∃ ρ : Equiv.Perm Site, (∀ s ∈ S, ρ s = s) ∧ Disjoint (A ∪ S) (ρ '' T) ∧ On Aᶜ (perm ρ Z) ∧ ∀ p, On Aᶜ (perm ρ (Z' p)) := by
  choose U u o using fun p : Option RayPrime => exists_on (p.elim Z Z')
  obtain ⟨ρ, fix, new⟩ := exists_copy (T := (T ∪ ⋃ p, U p) \ S) s ((t.union (countable_iUnion u)).mono sdiff_subset) (a.union s) disjoint_sdiff_right
  have k p : On Aᶜ (perm ρ (Option.elim p Z Z')) := on_perm.2 <| On.mono (o p) fun x m n => by
    by_cases h : x ∈ S
    exacts [disjoint_left.1 d h (fix x h ▸ n), disjoint_left.1 new (.inl n) ⟨x, ⟨.inr (mem_iUnion_of_mem p m), h⟩, rfl⟩]
  exact ⟨ρ, fix, new.mono_right (image_mono (subset_sdiff.2 ⟨subset_union_left, e.symm⟩)), k none, fun p => k (some p)⟩

variable {Q : Square Θ} [Q.Crossings]

theorem Setting.lenIn_explicit_kernels_le (S : Setting Q) (s : S.Moves (frob Θ) c) (pos : 0 < c) (tiny : (28 * S.N + 2) * c ≤ S.ε) (m : ξ.1 ∈ Icc 0 1) {A B : α → PrimePlace L → L.Sub Unit}
    (series : ∀ a, ∃ J, On Tᶜ J ∧ S.Series (frob Θ) ξ (5 * c) (9 * S.ε) J (A a) (B a)) (z : LevelConstantPair W Θ T H Z Z') (d : Disjoint S.F.sites T) (o : On S.F.sitesᶜ Z)
    (o' : ∀ p, On S.F.sitesᶜ (Z' p)) (low : S.Λ * ht Z ≤ c * S.h / S.θ) (cong : S.w (fun x => Q.reductionRankModulo x S.δ (Z' x.1) Z) ≤ c * S.h / S.θ)
    (f : Mat (α × Unit ⊕ ι) κ) {t : κ → ℝ} (p : ∀ k, t k ∈ Icc 0 (S.θ - S.h)) :
    S.w (fun x => |lenIn Q x t f ((Lin.Sub.pi (A · x)).prod Z) - lenIn Q x t f ((Lin.Sub.pi (B · x)).prod (Z' x.1))|) ≤
      6 * S.θ * (18 * Nat.card α + 2 * Nat.card ι + (Nat.card (α × Unit ⊕ ι) + Nat.card κ + 1) * (5 * Nat.card α + Nat.card ι + 10)) * S.ε := by
  obtain ⟨P, σ, mem, new, old⟩ := exists_emb z
  choose J on j using series
  have K φ := old _ (S.F.K_mem φ) (On.mono (S.F.on_K φ) d.subset_compl_right)
  have moves {c'} (l : c ≤ c') : S.Moves σ c' :=
    ⟨fun φ => (K φ).1, fun x φ => (K φ).2 x, fun ξ m τ p => (s.small ξ m τ p).mono (mul_le_mul_of_nonneg_right l S.m_pos.le)⟩
  have small : S.Small σ (c * S.h / S.θ) Z := ⟨mem, z.bdl, low, S.swap σ mem ▸ by simpa only [new] using cong⟩
  replace old a := old _ (j a).first.small.mem (on a)
  have h₁ := (Carries.pi fun a => (j a).second.congr (σ' := fun _ => .id P) (old a).1 fun _ => rfl).prod (((moves le_rfl).second m).const small.id o fun _ => o)
  have h₂ := (Carries.pi fun a => (j a).first.congr (old a).1 (old a).2).prod (((moves le_rfl).first m).const small o fun x => new x ▸ o' _)
  simp only [new, PartialRankEmbedding.id_apply] at h₁ h₂
  have := S.scales.thick
  grw [Series.lenIn ⟨h₁, h₂⟩ (moves (by linarith [show 0 ≤ (5 * Nat.card α + Nat.card ι) * c by positivity])) m f p]
  linear_combination 6 * S.θ * (Nat.card (α × Unit ⊕ ι) + Nat.card κ + 1) * (5 * Nat.card α + Nat.card ι + 1) * tiny

theorem Comparable.test_le {x} (k : Comparable Q c x) (c0 : 0 < c) {V} (eq : V = (1 * log x.1 / classDeg) • Θ.primes.div x.1) (n : Numbers V) (p : 0 < θ) (g : 0 < γ)
    {d : κ → ℝ} (z : 0 ≤ d) (f : Mat ι κ) (X Y : L.Sub ι) : c * θ * |testAt V x.2 θ .snd (scaledGraph n d f X) - testAt V x.2 θ .snd (scaledGraph n d f Y)| ≤
      2 * (Nat.card κ * (γ * θ)) + ∑ i ∈ .range (⌊c⁻¹ / γ⌋₊ + 1),
        |lenIn Q x (fun k => i * γ * max (θ - d k) 0) f X - lenIn Q x (fun k => i * γ * max (θ - d k) 0) f Y| := by
  have u := k.pos; have := k.order_pos; have := log_prime_pos x.1; have one : (1 : ℝ) ≤ classDeg := mod_cast classDeg_pos
  obtain ⟨ρ, e⟩ : ∃ ρ, ord V x.2 = ρ * Q.unit x := ⟨_, (div_mul_cancel₀ _ u.ne').symm⟩
  have e' : log x.1 / classDeg * order (Θ.primes.div x.1) x.2 = ρ * Q.unit x := by rw [← e, eq, ord_place_smul _ (Θ.primes.div_nonneg _) (by positivity), k.ord_eq, one_mul]
  have lo : c ≤ ρ := le_of_mul_le_mul_right (e' ▸ k.unit_le) u
  have hi : ρ ≤ c⁻¹ := le_of_mul_le_mul_right ((le_inv_mul_iff₀ c0).2 (by grw [← e', div_le_self this.le one, k.le_unit])) u
  have r := c0.trans_le lo
  have near X : |ρ * θ * testAt V x.2 θ .snd (scaledGraph n d f X) - lenIn Q x (fun k => ⌊ρ / γ⌋₊ * γ * max (θ - d k) 0) f X| ≤ Nat.card κ * (γ * θ) := by
    rw [lenIn, sub_div' u.ne', abs_div, abs_of_pos u, div_le_iff₀ u, mul_right_comm, mul_right_comm ρ, ← e, testAt_scaledGraph f X n (e ▸ mul_pos r u) p z, mul_assoc]
    refine abs_length_sub_le f X fun k => ?_
    have a := (le_div_iff₀ g).1 (Nat.floor_le (div_pos r g).le)
    rw [e, mul_right_comm, ← sub_mul, ← sub_mul, abs_of_nonneg (by positivity [sub_nonneg.2 a])]; gcongr
    exacts [by linarith [(div_lt_iff₀ g).1 (Nat.lt_floor_add_one (ρ / γ))], max_le (sub_le_self _ (z k)) p.le]
  grw [← Finset.single_le_sum (a := ⌊ρ / γ⌋₊) (fun _ _ => abs_nonneg _) (Finset.mem_range_succ_iff.2 (by gcongr)), lo]
  rw [← abs_of_pos (mul_pos r p), ← abs_mul, mul_sub]; have := near X; have := near Y; grind only [abs, max_def]

variable (Q)

theorem eventually_setting (T0 : T.Countable) (c0 : 0 < c) (C) {b} (b0 : 0 < b) (e : ε ∈ Ioc 0 (1 / 2)) (p : 0 < θ) (thin : h ∈ Ioc 0 (ε * θ)) :
    ∀ᶠ η in 𝓝[>] 0, ∀ t w, exp (-t) ≤ η ^ 20 → InWindow Q c C t w → ∃ S : Setting Q, S.w = w ∧ S.ε = ε ∧ S.θ = θ ∧ S.h = h ∧ S.N = ⌈θ / (ε * h)⌉₊ ∧
      S.δ = c * η ^ 8 ∧ S.Λ = η ^ 5 ∧ 2 * sideOf S.ℓ ≤ exp (-η⁻¹ ^ 2) ∧ (∃ n, ∃ z : Fin n → Posn, Tiling 1 S.ℓ z) ∧
      S.F.width ∈ Icc (η⁻¹ ^ 2) (2 * η⁻¹ ^ 2) ∧ Disjoint T S.F.sites ∧ ∀ b' ≥ b, S.Moves (frob Θ) b' := by
  obtain ⟨E, E0, energy⟩ := Q.exists_E_strip_log
  have e0 := e.1; have h0 := thin.1
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_small (f := (· ^ 2)) (c := ε), eventually_small (f := fun η => η ^ 2 * (θ + h)) (c := 1),
    eventually_small (f := fun η => C * η ^ 7) (c := c * c), eventually_small (f := fun η => 2 * (c * η ^ 8)) (c := h),
    eventually_small (f := fun η => c * η ^ 8) (c := b * h), eventually_small (f := fun η => 2 * η ^ 3 * (exp (1 + 1) * θ + 3 * boxDim * E * exp 1 * θ ^ 2)) (c := b * h)]
    with η ⟨pos, one⟩ l₁ l₂ l₃ l₄ l₅ l₆ t w far win
  have big : 1 ≤ η⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ pos).2 one)
  obtain ⟨F, width, d⟩ := Q.exists_factor_eq T0 (n := ⌈η⁻¹ ^ 2⌉₊) (Nat.ceil_pos.2 (by positivity))
  have wide : F.width ∈ Icc (η⁻¹ ^ 2) (2 * η⁻¹ ^ 2) := width ▸ ⟨Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  obtain ⟨ℓ, long, fine, g, tiles⟩ := Moderate.exists_fine big
  have side : sideOf ℓ ≤ exp (-η⁻¹ ^ 2) := by linarith [sideOf_nonneg ℓ]
  have short : ℓ ≤ 1 := (le_sideOf ℓ).trans (side.trans (by simp [sq_nonneg]))
  have v := F.width_pos; have := win.nonneg
  refine ⟨⟨⟨w, c * η ^ 8, η ^ 5, win.mass_eq, win.comparable.mono fun _ k => k.1, by positivity, by positivity, fun x y => (win.loss_le (by positivity) x y).trans <|
    mul_le_mul_of_nonneg_right (by grw [far]; field_simp; linarith) (sub_nonneg.2 (ht_inf_le x y))⟩, F, ε, ℓ, θ, h, _,
    ⟨.zero, e.2, long, ?_, h0, thin.2, (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), ?_⟩, l₄⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fine, tiles, wide, d,
    fun b' l => ⟨F.K_mem, fun _ _ => rfl, fun ξ m τ k => Random.small_strip F _ m.1 long.le k.1 (F.bundle_K (Q.tame_strip k.1)) ?_ ?_⟩⟩
  · grw [side, ← l₁, exp_neg, inv_le_inv₀ (exp_pos _) (a := exp _) (b := η⁻¹ ^ 2) (by positivity) |>.2 (by linarith [add_one_le_exp (η⁻¹ ^ 2)])]; simp
  · grw [short, ← wide.1, mass_zero]; field_simp; linarith
  · have := k.1
    have : 0 ≤ log (2 / ℓ) := log_nonneg ((one_le_div long).2 (by linarith))
    dsimp only [Setting.m]
    grw [F.ht_K_le (Q.tame_strip k.1), energy _ _ _ long short k.1, comass_strip_le long.le k.1, add_le_add m.2 (sideOf_le_one short), m.2, k.2, g, l]
    have := wide.2; generalize exp (1 + 1) = a, exp_pos (1 + 1) = a0 at *; field_simp at this ⊢; linear_combination l₆ + η ^ 3 * a * θ * this
  · dsimp only [Setting.m]; grw [l₅, l]; field_simp; rfl

theorem exists_power {P : ℝ → Prop} (h : ∀ᶠ η in 𝓝[>] 0, P η) : ∃ N : ℕ, ∀ H ≥ (2 : ℝ), ∀ t, H ^ N ≤ exp t → ∃ η > 0, P η ∧ η * H ≤ 1 ∧ exp (-t) ≤ η ^ 20 := by
  obtain ⟨k, one, all⟩ := ((eventually_ne_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    (eventually_forall_ge_atTop.2 (tendsto_inv_atTop_nhdsGT_zero.eventually h)))).exists
  refine ⟨k * 20, fun H l t far => ⟨_, by positivity, all (H ^ k) (by gcongr), inv_mul_le_one_of_le₀ (le_self_pow₀ (by linarith) one) (by positivity), ?_⟩⟩
  grw [exp_neg, ← far, pow_mul, inv_pow]

variable [HasCopies L] [Q.Division] (Y : Coordinate W) [M : Q.HasMembers Y]
include M

theorem _root_.RankTwoForms.Square.reciprocal (same : ∀ p, Θ.primes.div p = W.primes.div p) : Reciprocal Θ Y.toRules := by
  refine ⟨fun {α ι κ} _ _ _ ϖ m σ f n d θ ε z p e => ?_⟩
  have := Fintype.ofFinite α; have := classDeg_pos
  obtain ⟨c, c0, C, C0, windows⟩ := exists_inWindow Q (half_pos e)
  obtain ⟨t₀, windows⟩ := eventually_atTop.1 windows
  have pick {P : ℝ → Prop} (h : ∀ᶠ η in 𝓝[>] 0, P η) : ∃ η > 0, P η := (eventually_mem_nhdsWithin.and h).exists
  obtain ⟨γ, γ0, mesh⟩ := pick (eventually_small (f := fun γ => 2 * (Nat.card κ * (γ * θ))) (c := c * θ * ε ^ 2 / (36 * classDeg)))
  obtain ⟨ϑ, ϑ0, thick⟩ : ∃ ϑ > 0, ϑ = 2 * (c⁻¹ * θ) := ⟨_, by positivity, rfl⟩
  obtain ⟨ε₁, e₁, half, few, error⟩ := pick <| (eventually_small (f := fun x => x) (c := 1 / 2)).and <| (eventually_small (f := fun x => Fintype.card α * (x + x / C)) (c := ε)).and <|
    eventually_small (c := c * θ * ε ^ 2 / (36 * classDeg)) (f := fun x => (⌊c⁻¹ / γ⌋₊ + 1 : ℕ) *
      (6 * ϑ * (18 * Nat.card α + 2 * Nat.card ι + (Nat.card (α × Unit ⊕ ι) + Nat.card κ + 1) * (5 * Nat.card α + Nat.card ι + 10)) * x))
  obtain ⟨h, h0, thin, drift⟩ := pick <| (eventually_small (f := fun x => x) (c := ε₁ * ϑ)).and <|
    eventually_all.2 fun j => eventually_drift_fn Y (m j) (σ j) Q (div_pos e₁ C0)
  obtain ⟨a, a0, a₁, a₂⟩ := pick <| (eventually_small (f := fun x => x) (c := ε₁)).and (eventually_small (f := ((28 * ⌈ϑ / (ε₁ * h)⌉₊ + 2) * ·)) (c := ε₁))
  obtain ⟨b, b0, b₁, b₂⟩ := pick <| (eventually_small (f := fun x => x) (c := a)).and (eventually_small (f := (· * (10 * ϑ + 4))) (c := a * h * ε₁))
  have T0 : (⋃ j, ϖ j '' Y.sites).Countable := countable_iUnion fun _ => Y.countable.image _
  refine (exists_power <| (eventually_setting Q T0 c0 C b0 ⟨e₁, half⟩ ϑ0 ⟨h0, thin⟩).and <|
    (eventually_all.2 fun j => (drift j).and ((eventually_dist_fn Y (m j) (σ j) b0).and (eventually_entry (c := c) Y (m j) (σ j) Q same C b0))).and <|
    (eventually_small (f := (· ^ 20)) (c := exp (-t₀))).and <| (eventually_small (f := (2 * ϑ * · ^ 2)) (c := b)).and <|
    (eventually_small (f := (· ^ 4)) (c := a * h / ϑ)).and (eventually_small (f := (9 * classDeg * C * · ^ 7)) (c := a * h / ϑ))).imp fun N all H two t far => ?_
  obtain ⟨η, pos, ⟨setting, members, l₁, l₂, l₃, l₄⟩, size, far⟩ := all H two t far
  obtain ⟨w, win, cover⟩ := windows t (by simpa using far.trans l₁)
  obtain ⟨S, rfl, rfl, rfl, rfl, layers, depth, low, short, ⟨_, y, tiles⟩, wide, fresh, moves⟩ := setting t w far win
  clear all setting windows drift pick
  have good j g : ∃ bad : Set Posn, volume bad ≤ .ofReal (S.ε + S.ε / C) ∧ ∀ q ξ, posn ξ ∈ boxAt (y q) S.ℓ → log (Lattices.size g) ≤ H → posn ξ ∉ bad →
      ∃ J, On (S.F.sites ∪ ϖ j '' Y.sites) J ∧ S.Series (frob Θ) (y q) (5 * a) (9 * S.ε) J (fun x => perm (ϖ j) (Y.member (.ofPoint g 1 (x.1.leg * .exp ξ) (σ j)) (m j)))
        fun x => perm (ϖ j) (Y.member (.ofPoint g x.1.leg (.exp ξ) (σ j)) (m j)) := by
    by_cases k : log (Lattices.size g) ≤ H; swap; exact ⟨∅, by simp [k]⟩
    replace k : η * log (Lattices.size g) ≤ 1 := by grw [k, size]
    obtain ⟨drift, cont, entry⟩ := members j
    obtain ⟨B, v, drift⟩ := drift g k t far
    obtain ⟨B', v', series⟩ := S.exists_series (entry g k t far S.toRandom S.F (ϖ j) win depth low wide (disjoint_iUnion_left.1 fresh j))
      (fun s t l => by simpa using cont g k s t (l.trans short)) (moves b le_rfl) b0 b₁ a₁ b₂ (by grw [← wide.1, ← l₂]; field_simp; rfl) tiles
    refine ⟨B' ∪ B, by grw [measure_union_le, v, v', ENNReal.ofReal_add e₁.le (by positivity)], fun q ξ i _ out => ?_⟩
    have fn := (M.isFn ⟨g, σ j⟩ (m j)).toIsFn
    have z := fn.drift_nonneg (h := 3 * S.h) (by positivity)
    have bdd := bdd_drift fn (h := 3 * S.h) (by positivity)
    have l := (win.prime_le ((bdd.comp _).add (bdd.comp _)) fun _ => add_nonneg (z _) (z _)).trans ((le_div_iff₀' C0).1
      (drift (posn ξ) (tiles.subset 0 q (by rwa [zero_add])) fun h => out (.inr h)))
    have eq s : Q.drift (3 * S.h) (fun s => perm (ϖ j) (Y.fn ⟨g, σ j⟩ (m j) s)) s = Q.drift (3 * S.h) (Y.fn ⟨g, σ j⟩ (m j)) s := by simp [Square.drift]
    have first (p : RayPrime) := M.tr_fn_eq Y ⟨g, σ j⟩ (m j) Q (s := p.leg) (w := .exp ξ) (σ := p.frob) (t := posn ξ - p.frob) rfl (add_sub_cancel ..).symm
    have second (p : RayPrime) : Y.fn ⟨g, σ j⟩ (m j) (posn ξ + p.frob) = _ := Y.fn_add_frob ⟨g, σ j⟩ (m j) (.exp ξ) p
    have := series q _ i (fun h => out (.inl h))
    simp only [eq, (Θ.tr _).map_perm _ ((M.isFn ⟨g, σ j⟩ (m j)).mem _), first, second] at this
    exact this ((S.w.mono fun _ => le_add_of_nonneg_right (z _)).trans l) ((S.w.mono fun _ => le_add_of_nonneg_left (z _)).trans l)
  choose bad vol good using good
  have null := (ae_eq_set.1 ((tiles.ae_eq 0).trans (boxAt_ae_eq le_rfl))).2
  simp only [zero_add, Prod.fst_zero] at null
  refine ⟨fun g => (⋃ j, bad j g) ∪ Prod.fst ⁻¹' Icc 0 1 \ ⋃ q, boxAt (y q) S.ℓ, fun g => ?_, fun g T Z Z' ξ i twins hg => ?_⟩
  · grw [measure_union_le, null, measure_iUnion_fintype_le, Finset.sum_le_sum fun j _ => vol j g, ← few]; simp [ENNReal.ofReal_mul]
  intro test
  obtain ⟨q, i⟩ : ∃ q, α → posn ξ ∈ boxAt (y q) S.ℓ := by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty α
    · exact ⟨⟨0, Nat.pos_of_ne_zero fun h => by simpa [h] using tiles.card_mul⟩, isEmptyElim⟩
    · exact (mem_iUnion.1 (by_contra fun n => (hg j).2.1 (.inr ⟨⟨i.1.1, i.2.1⟩, n⟩))).imp fun _ h _ => h
  obtain ⟨ρ, fix, apart, off, off'⟩ := exists_perm_disjoint_sites T0 S.F.countable fresh twins.countable (disjoint_iUnion_left.2 fun j => (hg j).2.2) Z Z'
  have H0 : H ≤ η⁻¹ := by simpa using (le_inv_mul_iff₀ pos).2 size
  have each k (mem : k ∈ Finset.range (⌊c⁻¹ / γ⌋₊ + 1)) := S.lenIn_explicit_kernels_le (moves a b₁) a0 (layers ▸ a₂) (ξ := y q)
    ⟨tiles.fst_nonneg q, by linarith [tiles.fst_le q, sideOf_nonneg S.ℓ, sideOf_one]⟩
    (fun j => (good j (g j) q ξ (i j) (hg j).1 fun h => (hg j).2.1 (.inl (mem_iUnion_of_mem j h))).imp fun _ => .imp_left fun o =>
      On.mono o (apart.mono_left (union_subset_union_right _ (subset_iUnion _ j))).subset_compl_right) (twins_image_perm twins ρ) (apart.mono_left subset_union_left) off off'
    (by grw [low, (twins_image_perm twins ρ).ht_le, H0, ← l₃]; field_simp; rfl) (by
      grw [depth, win.reductionRankModulo_le (pow_pos pos 8) (fun _ => perm ρ Z) fun p => perm ρ (Z' p), primeSum_le_const (a := H * η ^ 8) (by positivity)
        fun p _ => by simpa only [same, Planes.power_eq] using (twins_image_perm twins ρ).congruent p (pow_pos pos 8), H0, ← l₄]; field_simp; rfl)
    f (t := fun j => k * γ * max (θ - d j) 0) fun j => ⟨by positivity, by
      grw [(le_div_iff₀ γ0).1 ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_range_succ_iff.1 mem)), max_le (sub_le_self _ (z j)) p.le]; linarith [S.scales.two_le]⟩
  have undo (x : PrimePlace L) (t : κ → ℝ) (P : α → Planes.Problem) Z : lenIn Q x t f ((Lin.Sub.pi fun j => perm (ϖ j) (Y.member (P j) (m j))).prod (perm ρ Z)) =
      lenIn Q x t f ((Lin.Sub.pi fun j => perm (ϖ j) (Y.member (P j) (m j))).prod Z) := by
    rw [lenIn, lenIn, ← length_perm f (.prod _ Z) ρ, Lax.map_prod, Lax.map_pi]; congr! 5 with j
    exact (On.fixed (On.image (Y.on _) _) fun s h => fix s (mem_iUnion_of_mem j h)).symm
  simp only [undo] at each
  have bdd (s w : PrimePlace L → Leg) (Z : PrimePlace L → L.Sub ι) : Bdd fun x => test x (s x) (w x) (Z x) := .of_mem fun _ => ⟨testAt_nonneg .., testAt_le_card ..⟩
  have bdd := ((bdd (fun _ => 1) (·.1.leg * .exp ξ) fun _ => Z).sub (bdd (·.1.leg) (fun _ => .exp ξ) (Z' ·.1))).abs
  have mean := S.w.mono_ae (win.comparable.mono fun x k => k.test_le c0 (by rw [same, Planes.power_eq]) (n x.1) p γ0 z f _ _) ((Bdd.const (c * θ)).mul bdd)
  expand_mean at mean
  grw [Finset.sum_le_sum each, Finset.sum_const, Finset.card_range, nsmul_eq_mul, error, mesh, ← le_div_iff₀' (by positivity)] at mean
  refine (cover _ fun p => ?_).trans ?_
  · simp only [test, mem_ofPred_eq]; exact measurableSet_lt measurable_const (by fun_prop)
  grw [S.w.prob_gt_le (fun _ => abs_nonneg _) e bdd, mean]
  apply ENNReal.ofReal_le_ofReal; field_simp; norm_num

end RankTwoForms.Square.Mirror
