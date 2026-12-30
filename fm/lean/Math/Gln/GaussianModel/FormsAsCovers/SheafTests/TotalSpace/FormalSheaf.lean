import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.SpecialFibre
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ShtukaSatakeRecurrence
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

namespace FormsAsCovers.Tests.Sheaves.Formal
variable {P : Type} {T : Sheaves P} {S Z Z' U V W : P → ℝ} (F : T.Formal Z) {t : T.Ob → ℝ} {a : ℝ}

theorem below (e : T.Eff U) (c : ℝ) (p : 0 ≤ c) (l : ∀ p, U p ≤ c * Z p) : Below U Z := ⟨c, p, fun p => (abs_of_nonneg (e.2 p)).trans_le (l p)⟩

variable (ht : T.IsTest (T.LiesOn S) a t) (z : T.Flat S Z) (pZ : 0 ≤ Z)
include ht z pZ

theorem eq_zero (f : T.Flat S V) (pV : 0 ≤ V) (on : T.LiesOn S (T.cone V (F.cone Z))) (s : T.Slight S V Z t) : t (T.cone V (F.cone Z)) = 0 := by
  have e : T.Eff Z := ⟨z.div, pZ⟩
  have flat : Period.FlatAt T S V := ⟨⟨f.div, pV⟩, fun n _ => (f.neg.nsmul n).mass_le⟩
  obtain ⟨k, kills⟩ := F.liesOn e (below e 1 zero_le_one (by simp))
  obtain ⟨c, _, s⟩ := s (k + k)
  refine eq_zero_of_bounded (b := c * ((T.cost 1 + 1) * T.mass (T.cone V (F.cone Z)))) fun n => ?_
  obtain ⟨on', e, -⟩ := flat.multiples ht on n
  obtain ⟨A, ext, -, same⟩ := T.rotate (T.ext_cone (flat.nsmul n).1 (F.cone Z))
  have pos : 0 ≤ (k : ℝ) • Z := smul_nonneg k.cast_nonneg pZ
  have := T.kills_ext ext pos pos kills ((same _).2 (T.kills_twist _ kills))
  grw [← e, s _ on' (by rwa [Nat.cast_add, add_smul]), T.cone_comm flat.1 (flat.nsmul n).1, (flat.nsmul n).mass_cone on]

theorem eq_zero' (u : T.Eff U) (on : ∀ M, T.LiesOn Z M → T.LiesOn S (T.cone U M)) (s : T.Slight S Z U t) : t (T.cone U (F.cone Z)) = 0 := by
  have flat : Period.FlatAt T S Z := ⟨⟨z.div, pZ⟩, fun n _ => (z.neg.nsmul n).mass_le⟩
  have b (n : ℕ) : Below (n • Z) Z := below (flat.nsmul n).1 n n.cast_nonneg (by simp)
  have b₁ : Below Z Z := by simpa using b 1
  have lies (n : ℕ) := on _ ((F.liesOn (flat.nsmul n).1 (b n)).of_isBelow (b n))
  have one : T.LiesOn S (T.cone U (F.cone Z)) := by simpa using lies 1
  have e (n : ℕ) : t (T.cone U (F.cone ((n + 1) • Z))) = (n + 1) * t (T.cone U (F.cone Z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ext := T.cone_ext u (F.add (flat.nsmul (n + 1)).1 flat.1 (b _) b₁)
      rw [← succ_nsmul, T.cone_twist u z.neg.div] at ext
      rw [ht.additive ext ((thick_liesOn _).twist _ (lies _)) (lies _) one, z.neg.test_twist ht (lies _), ih]; push_cast; ring
  obtain ⟨c, _, s⟩ := s 2
  refine eq_zero_of_bounded (b := c * ((T.cost 1 + 1) * T.mass (T.cone U (F.cone Z)))) fun n => ?_
  have := s _ (lies (n + 1)) (T.kills_cone u _)
  grw [T.cone_comm flat.1 u, F.comm flat.1 (flat.nsmul _).1 b₁ (b _), T.cone_comm u (flat.nsmul _).1, (flat.nsmul _).mass_cone one, e] at this
  grw [← this, abs_mul, abs_mul]; gcongr; simp

theorem congr (u : T.Eff U) (le : U ≤ Z) (b : Below (Z - U) S) (f : T.Flat S V) (g : T.Flat S W) (pV : 0 ≤ V) (pW : 0 ≤ W)
    (on : ∀ M, T.LiesOn Z M → T.LiesOn S (T.cone V M) ∧ T.LiesOn S (T.cone W M)) (sup : V ⊔ W ∈ T.Div) (eq : ∀ p, 0 < U p → V p = W p) :
    t (T.cone V (F.cone Z)) = t (T.cone W (F.cone Z)) := by
  have q := thick_liesOn (T := T) S
  suffices ∀ {V X}, T.Flat S V → 0 ≤ V → (∀ M, T.LiesOn Z M → T.LiesOn S (T.cone V M)) → X ∈ T.Div → V ≤ X → (∀ p, 0 < U p → X p = V p) →
      t (T.cone V (F.cone Z)) = t (T.cone X (F.cone U)) from
    (this f pV (on · · |>.1) sup le_sup_left (by simp +contextual [eq])).trans (this g pW (on · · |>.2) sup le_sup_right (by simp +contextual [eq])).symm
  intro V X f pV on x l eq
  have v : T.Eff V := ⟨f.div, pV⟩
  have d : T.Eff (Z - U) := ⟨sub_mem z.div u.1, sub_nonneg.2 le⟩
  have w : T.Eff (X - V) := ⟨sub_mem x f.div, sub_nonneg.2 l⟩
  have bU : Below U Z := below u 1 zero_le_one fun p => by simpa using le p
  have bD : Below (Z - U) Z := below d 1 zero_le_one fun p => by simpa using u.2 p
  have apart : U ⊓ (X - V) = 0 := funext fun p => (u.2 p).eq_or_lt.elim (fun z => by simp [← z, l p]) fun h => by simpa [eq p h] using h.le
  have zero := ((thick_liesOn _).twist (-V) (((thick_liesOn _).cone w (F.liesOn u bU)).inf (liesOn_cone w _) u w (apart ▸ zero_mem _))).mass_eq apart.le
  have first := q.twist (-U) ((F.liesOn d bD).of_isBelow b)
  have last := on _ ((F.liesOn u bU).of_isBelow bU)
  have x := T.cone_ext v (F.add d u bD bU)
  have y := T.cone_add w v (F.cone U)
  rw [sub_add_cancel] at x y
  rw [ht.additive x (q.cone v first) (q.ext₂ x (q.cone v first) last) last, ht.additive y (q.zero zero) (q.ext₂ y (q.zero zero) last) last,
    Box.test_cone f pV ht first, ht.additive.zero (q.zero zero) zero]

end FormsAsCovers.Tests.Sheaves.Formal

namespace FormsAsCovers.Tests.Hecke.Good
open Grand Global NumberField Filter Space Cusp Real Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph band step)

variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] (G : Good n N) [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)]
  [Subsingleton (InfinitePlace (Fld n))] {x : P → Pair n} (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det) (dets : Graph.IsChains fun p => (x p).det)
  [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ}
include h dets

local notation "𝐙" => G.Z Ω fun p => Pair.chain (x p)
local notation "𝐙'" => G.Z' Ω fun p => Pair.chain (x p)
local notation "𝐒" => G.S Ω fun p => Pair.chain (x p)

theorem recurrence_formal {f : Lattices n N → ℝ} (w : IsWeight f) (s : ∀ {z}, f z ≠ 0 → |spot z - σ| ≤ 1 / 4) : ∀ᶠ T in (space Ω).rich, T.HasAngles 𝐒 →
    ∀ a χ, T.IsTest (T.LiesOn 𝐒) a χ → ∀ F : T.Formal 𝐙, G.combination K T f χ (T.cone 𝐙' (F.cone 𝐙)) = 0 := by
  let B (j : Fin (frank n + 1)) := G.linked Ω x (σ + j * step G.v)
  have dB (j) : B j ∈ (space Ω).Div := G.linked_div h dets _
  have dZ := Space.mem_div (G.flat h).1.1; have dZ' := G.div' h
  obtain ⟨pZ, pZ'⟩ := G.nonneg h
  obtain ⟨C, pC, eq⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ j p, C * 𝐙' p < 𝐙 p → B j p = 𝐙' p := ((eventually_ge_atTop 1).and <| eventually_all.2 fun j : Fin (frank n + 1) =>
    (eventually_ge_atTop (exp (σ + j * step G.v - step G.v / 2))⁻¹).mono fun C l p lt =>
      G.linked_eq h ((inv_mul_lt_iff₀ (exp_pos _)).1 ((mul_le_mul_of_nonneg_right l (pZ' p)).trans_lt lt))).exists
  have le (p) : min (𝐙 p) (C * 𝐙' p) ≤ C * 𝐒 p := (min_le_min (le_mul_of_one_le_left (pZ p) pC) le_rfl).trans (mul_min_of_nonneg _ _ (by positivity)).ge
  filter_upwards [decompose (G.fibre h) K w s dB, G.eventually_flat h, eventually_div (inf_div dZ (Submodule.smul_mem _ C dZ')),
    eventually_all.2 fun j : Fin (frank n + 1) => G.linked_flat h dets (σ + j * step G.v), eventually_all.2 fun j => eventually_div (sup_div (dB j) dZ'),
    Space.eventually_inf dZ dZ', eventually_all.2 fun j => Space.eventually_inf dZ (dB j)] with T dec ⟨z, z'⟩ dD fl sup inf inf' an a χ t F
  have eZ : T.Eff 𝐙 := ⟨z.div, pZ⟩
  have eB (j) : T.Eff (B j) := ⟨(fl j).div, G.linked_nonneg _⟩
  have on (M) (m : T.LiesOn 𝐙 M) := inf _ ((thick_liesOn _).cone ⟨z'.div, pZ'⟩ m) (liesOn_cone ⟨z'.div, pZ'⟩ M)
  have on' (j M) (m : T.LiesOn 𝐙 M) : T.LiesOn 𝐒 (T.cone (B j) M) := (inf' j _ ((thick_liesOn _).cone (eB j) m) (liesOn_cone (eB j) M)).of_le C fun p _ =>
    le_trans (le_min (min_le_left ..) <| (le_or_gt _ _).elim min_le_of_left_le fun l => min_le_of_right_le ((eq j p l).trans_le (le_mul_of_one_le_left (pZ' p) pC))) (le p)
  have lies := on _ (F.liesOn eZ (Formal.below eZ 1 zero_le_one (by simp)))
  refine abs_nonpos_iff.1 (le_of_forall_gt fun η p => ?_)
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p (T.mass (T.cone 𝐙' (F.cone 𝐙)))
  obtain ⟨δ, δ', ⟨_, t₁⟩, t₂, s₁, s₂, b⟩ := dec an a χ t ε p
  have e (j) := (F.congr (t₂ j).choose_spec z pZ (U := 𝐙 - 𝐙 ⊓ C • 𝐙') ⟨sub_mem z.div dD, sub_nonneg.2 inf_le_left⟩
    (sub_le_self _ (le_inf pZ (smul_nonneg (by positivity) pZ')))
    (by rw [sub_sub_cancel]; exact Formal.below ⟨dD, le_inf pZ (smul_nonneg (by positivity) pZ')⟩ C (by positivity) le) (fl j) z' (eB j).2 pZ'
    (fun M m => ⟨on' j M m, on M m⟩) (sup j) fun p l => eq j p (by simpa using l)).symm.trans
      (F.eq_zero' (t₂ j).choose_spec z pZ (eB j) (on' j) (s₂ j j (G.linked_under h (σ + j * step G.v))))
  exact lt_of_le_of_lt (by simpa [F.eq_zero t₁ z pZ z' pZ' lies s₁, e, mul_comm ε] using b _ lies) lt

theorem satake_formal {φ α} (t : IsTame N φ) (hα : RamanujanBound.Statement.HasSatake G.v φ α) {ψ : ℝ → ℂ} (l : LocallyLipschitz ψ) (s : ψ.support ⊆ Metric.closedBall σ (1 / 4)) :
    ∀ᶠ T in (space Ω).rich, T.HasAngles 𝐒 → ∀ a χ, T.IsTest (T.LiesOn 𝐒) a χ → ∀ F : T.Formal 𝐙,
      ∑ j : Fin (frank n + 1), (-1) ^ j.1 * (G.v.asIdeal.absNorm : ℝ) ^ j.1.choose 2 *
        K.net.test T (weight N φ fun s => RamanujanBound.heckeValue G.v.asIdeal.absNorm α j * ψ (s - j * log G.v.asIdeal.absNorm)) 𝐒 χ (T.cone 𝐙' (F.cone 𝐙)) = 0 := by
  simpa only [combination, coeff, hecke_weight G.not_mem t hα] using G.recurrence_formal h dets K
    (t.isWeight l (.of_support_subset_isCompact (isCompact_closedBall ..) s)) (σ := σ) fun o => s fun z => o (by simp [weight, z])

end FormsAsCovers.Tests.Hecke.Good
