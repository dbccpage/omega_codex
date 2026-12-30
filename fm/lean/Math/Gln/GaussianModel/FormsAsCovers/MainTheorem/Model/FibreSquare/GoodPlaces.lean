import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ModeratePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ClosedConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.DenseUnits
import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.SiegelLemma

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit Grand.Limit.Build Grand.Place FormsAsCovers.Graph Filter Topology NumberField GaussianTensorProducts.Product.Transfer FormsAsCovers.Period
open Infinity.Pole (good)
open FormsAsCovers.Graph.Measure (orders)

variable {n : ℕ} [HasField n]

theorem exists_major {m d k : ℕ} {Z : Numbers (Joint n) m} {Q C} (q : IsPolytope Q) (below : ∀ φ : Joint n, Below Z d Q (fun G => |G φ|) (C * φ.gauge k)) :
    ∃ φ, Major Z d φ ∧ ∀ p : Pair n, Converges φ p.val → HasOrder (orders n k).weak p.chain ∧ HasOrder (orders (base n) k).weak p.det ∧
      maj (orders n k).weak p.chain + maj (orders (base n) k).weak p.det ≤ total φ p.val := by
  obtain ⟨⟨φ, s, a⟩, ψ, t, b⟩ := And.intro (orders n k).major (orders (base n) k).major
  have z (m) : (0 : Exponent m).gauge k = 0 := by simpa [Exponent.gauge] using Test.gauge_smul (0 : ℝ) (0 : Test (Fin m) ℝ) k
  refine (Major.exists_add (φ := (φ ·, 0)) (ψ := (0, ψ ·)) ⟨Q, q, _, .mul_left C (by simpa [Joint.gauge, z]), fun _ => below _⟩
    ⟨Q, q, _, .mul_left C (by simpa [Joint.gauge, z]), fun _ => below _⟩).imp fun χ => .imp_right fun h p c => ?_
  obtain ⟨x, y, e⟩ := h c
  replace a := a (c := p.chain) ((Summable.hasSum x).congr_fun (by simp [Pair.val]))
  replace b := b (c := p.det) ((Summable.hasSum y).congr_fun (by simp [Pair.val]))
  rw [one_mul] at a b
  exact ⟨a.1, b.1, e ▸ add_le_add a.2 b.2⟩

theorem isChains_place {k : ℕ} {S : Set (Pair n)} [Nonempty (Measure.Place k S)] :
    (IsChains fun p : Measure.Place k S => p.pair.chain) ∧ IsChains fun p : Measure.Place k S => p.pair.det := by
  have chains {m} [HasField m] {c : Measure.Place k S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, p.pair.val φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * p.strong) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  exact ⟨chains (·.pair.fixed) (fun ψ => ⟨(ψ, 0), by simp [Pair.val]⟩) fun p => p.abs_chain_le,
    chains (·.pair.det_fixed) (fun ψ => ⟨(0, ψ), by simp [Pair.val]⟩) fun p => p.abs_det_le⟩

theorem green_eq_zero {c : Chain n} (z : c.val = 0) (φ) : c.G φ = 0 :=
  let ⟨_, _, _, h⟩ := Build.exists_exponent (HasField.pos n).ne' 0; let ⟨_, _, e⟩ := h φ; (e c).trans (DFunLike.congr_fun z _)

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem not_stays_view {c : Chain n} (z : c.val = 0) (h) : ¬Tube.Stays (Tube.view c h) := not_stays fun φ => by simp [Tube.view, Chain.smul_G, green_eq_zero z]

variable (n) in
def IsRadius (ε : ℝ) : Prop := ∀ ⦃Z : Numbers (Joint n) (2 * frank n)⦄, Sized Z → LivesOn Z (Pair.val '' {p | IsRound p.chain}) →
  ∀ {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {f S}, m = d + 1 → Transfers Z Y d f → LivesOn Y S →
    LivesOn Y {G ∈ S | ∀ p : Pair n, IsRound p.chain → p.val = G.comp f → p ∈ good n ε}

open Classical in
variable (n) in
@[irreducible] def radius : ℝ := if h : ∃ ε > 0, IsRadius n ε then h.choose else 1

theorem radius_pos : 0 < radius n := by unfold radius; split_ifs with h; exacts [h.choose_spec.1, one_pos]

variable [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem isRadius (rank : 2 ≤ frank n) : IsRadius n (radius n) := by
  suffices h : ∃ ε > 0, IsRadius n ε by simp only [radius, h, dite_true]; exact h.choose_spec.2
  obtain ⟨η, pos, almost⟩ := Infinity.Pole.almost_mem_good hi two rank
  refine (exists_weak hi two pos).imp fun ε => .imp_right fun closed Z sized round E _ m d Y f S dim h lives => ?_
  obtain ⟨P₀, _, r⟩ := sized.exists_places round
  obtain ⟨P₁, _, r₁⟩ := sized.exists_places (r.lives (T := planar n) ((almost_tropical P₀ rank).mono fun p t => ⟨⟨t, (r.mem p).1⟩, (r.mem p).2⟩))
  obtain ⟨Q, q, big, ⟨k, C, below⟩, -⟩ := sized
  obtain ⟨φ, major, w⟩ := exists_major q below
  let P := Measure.Place k {p : Pair n | p.chain.IsPlanar}
  let A : Set (Val (Joint n)) := {G | Converges φ G ∧ ∃ p : Pair n, p.chain.IsPlanar ∧ p.val = G}
  have place {p : Pair n} (a : p.chain.IsPlanar) (c : Converges φ p.val) : p.val = 0 ∨ ∃ x : P, x.pair = p ∧ x.weak ≤ total φ p.val ∧ x.strong ≤ x.weak :=
    have ⟨x, y, l⟩ := w p c; (em _).imp_right fun z => ⟨⟨p, a, x, y, z⟩, rfl, l, add_le_add (x.mono (orders n k).le).2 (y.mono (orders _ k).le).2⟩
  let W : Spread Z (2 * frank n - 1) := ⟨Joined.two_mul_frank, ⟨_, free_of q, big⟩, _, φ, major, by rintro _ ⟨⟨p, -, rfl⟩, -⟩; simp [Pair.val, mul_add], fun ψ =>
    ⟨size (orders n k).strong ψ.1 + size (orders (base n) k).strong ψ.2, by
      rintro _ ⟨⟨p, m, rfl⟩, c⟩
      obtain z | ⟨x, rfl, a, b⟩ := place m.1.2 c
      · simp [z, total]
      · exact (x.abs_val_le ψ).trans (mul_le_mul_of_nonneg_left (b.trans a) (add_nonneg (size_nonneg ..) (size_nonneg ..)))⟩,
    major.livesOn Joined.two_mul_frank (r₁.lives (almost P₁ r₁.mem))⟩
  have : Nonempty P := by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, c⟩, z, -⟩ : W.Place := Classical.ofNonempty
    exact ((place m.1.2 c).resolve_left z).nonempty
  obtain ⟨chains, dets⟩ := isChains_place (k := k) (S := {p : Pair n | p.chain.IsPlanar})
  have sep : Separable φ A := by
    let _ : ∀ b : Bool, HasField (bif b then n else base n) := Bool.rec (baseField n) ‹HasField n›
    refine (Total.separable (val := fun p : P => p.pair.val) (fun _ => .rfl) (n := fun b : Bool => bif b then n else base n) (c := Bool.rec (·.pair.det) (·.pair.chain))
      (Bool.rec dets chains) Set.countable_empty (by simp) ?_).imp fun s => .imp_right fun h ψ ε o => (h ψ ε o).imp fun χ => .imp_right fun l => ?_
    · rintro _ ⟨φ, rfl⟩
      exact add_mem (b := fun p : P => p.pair.det.val φ.2) (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨true, φ.1, rfl⟩)))
        (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨false, φ.2, rfl⟩)))
    rintro _ ⟨c, p, m, rfl⟩
    obtain z | ⟨x, rfl, a, b⟩ := place m c
    exacts [by simp [z, total], (l x).trans (mul_le_mul_of_nonneg_left (b.trans a) o.le)]
  have limit (x : P) (c : Converges φ x.pair.val) {ψ} (h : ∀ D, IsToric D → (∀ G ∈ W.S, G ψ ≤ 0 → D G ≤ total φ G) → D x.pair.val ≤ total φ x.pair.val) :=
    GaussianTensorProducts.Product.Equation.exists_tends (x := x) (S := {p | p.pair ∈ good n η ∧ p.pair.val ψ ≤ 0}) fun u div o => by
      by_contra! no
      obtain ⟨D, t, near⟩ := exists_toric (val := fun p : P => p.pair.val) (w := (·.weak)) And.left one_pos (div.const_mul ((2 * total φ x.pair.val + 1) / u x))
      have := h D t <| by
        rintro _ ⟨⟨p, m, rfl⟩, c⟩ l
        obtain z | ⟨y, rfl, a, -⟩ := place m.1.2 c
        · simp [z, total, t.map_zero]
        have := total_nonneg φ x.pair.val
        linarith [(abs_le.1 (near y)).1, mul_nonpos_of_nonneg_of_nonpos (a := (2 * total φ x.pair.val + 1) / u x) (by positivity) (no y ⟨m, l⟩)]
      linarith [(abs_le.1 (near x)).2, div_mul_cancel₀ (2 * total φ x.pair.val + 1) o.ne', show x.weak ≤ _ from (w _ c).2.2]
  obtain ⟨ψ, sharp⟩ : ∃ ψ, ∀ p : Pair n, p.val ψ ≤ 0 ↔ p.chain.z = 0 := by
    obtain ⟨_, _, _, h⟩ := Build.exists_exponent (HasField.pos n).ne' 0
    obtain ⟨ψ, e⟩ : ∃ ψ, ∀ c : Chain n, c.anomaly 2 = c.val ψ := (h _).imp fun _ => And.right
    exact ⟨-(ψ, 0), fun p => by rw [map_neg, Chain.z, e, div_eq_zero_iff, or_iff_left (by positivity)]; simp [Pair.val]⟩
  refine ((h.major W.big W.dim major).livesOn dim (h.livesOn W dim (h.livesOn W dim lives sep 0) sep ψ)).mono ?_
  rintro G ⟨⟨⟨m, a⟩, b⟩, c : Converges φ (G.comp f)⟩
  refine ⟨m, fun p round e => ?_⟩
  rw [← G.comp_apply, ← e] at a b; rw [← e] at c
  obtain z | ⟨x, rfl, -⟩ := place round.2 c
  · have o : p.chain.val = 0 := AddMonoidHom.ext fun φ => by simpa [Pair.val] using DFunLike.congr_fun z (φ, 0)
    exact ⟨⟨⟨fun _ _ s => (not_stays_view o _ s).elim, round.1⟩, round.2⟩, fun ⟨_, b, _⟩ => (b.z_pos.ne' ((sharp p).1 (by simp [z]))).elim⟩
  refine ⟨⟨⟨fun g lin st => ?_, round.1⟩, round.2⟩, ?_⟩
  · obtain ⟨l, s, _, m, t⟩ := limit x c (b ⟨c, _, round.2, rfl⟩ c ((sharp _).2 (by simpa using st.sharp)))
    exact mem_tropical t (pr := (·.pair)) chains dets (mem_of_superset m fun p m => ⟨(sharp _).1 m.2, m.1.1.1.1⟩) g lin st
  · obtain ⟨l, s, _, m, t⟩ := limit x c (a ⟨c, _, round.2, rfl⟩ c (by simp))
    exact closed (P := P) (pr := (·.pair)) t chains dets (·.mem) (mem_of_superset m fun _ => And.left)

omit hi two in
theorem exists_sized_comap {E E' : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] {m d : ℕ} {Y : Numbers E' m} {f : E →+ E'} {Q} (dim : m = d + 1)
    (s : SiuInequalityTransfer (Y.comap f) (Y.comap f) (.id _)) (big : ∃ x, IsFree x ∧ 0 < top (Y.comap f) x) (q : IsPolytope Q) : ∃ A, IsPolytope A ∧ 0 < top (Y.comap f) (Chow.of A) ∧
      ∃ C, ∀ {φ M g}, 0 ≤ g → Below Y d Q (fun G => |G (f φ)|) (M * g) → Below (Y.comap f) d A (fun G => |G φ|) (C * |M| * g) := by
  subst dim
  obtain ⟨A, a, pos, C, h⟩ := s.exists_sized big (Y := Y) (f := f) (b := 0) .zero (by simp) q
  exact ⟨A, a, pos, C, fun z b => mul_assoc C _ _ ▸ h (isPolytope_abs _) (fun _ => abs_nonneg _) (by positivity) (b.mono q (by gcongr; exact le_abs_self _))⟩

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n} (T : Total.Core 𝓖 𝓗 S)

theorem livesOn_over {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {f S} (dim : m = d + 1) (h : Transfers T.count.numbers Y d f) (lives : LivesOn Y S) :
    LivesOn Y {G ∈ S | ∀ p : Pair n, IsRound p.chain → p.val = G.comp (f.comp (.inl ..)) → p ∈ good n (radius n)} := by
  refine isRadius hi two T.rank ?_ ((livesOn_comap (livesOn_round T) _).mono (Set.image_subset_iff.2 fun _ => id)) dim (h.comap _) lives
  obtain ⟨A, a, big, C, l⟩ := exists_sized_comap (f := .inl (Joint n) (ℕ →₀ ℝ)) Joined.two_mul_frank (siuInequalityTransfer_of_counts (T.variety.counts.comap _)) (by
    obtain ⟨⟨c, p, e⟩, R : 𝓖.factor.Ruler⟩ := T.count.restrict, (Classical.ofNonempty : 𝓖.factor.Ruler)
    refine ⟨_, (free_of R.polytope).map (-.inl ..), (mul_pos p ((div_pos_iff_of_pos_right (by positivity)).1 R.big)).trans_eq ((congr($e _)).symm.trans ?_)⟩
    rw [top_comap, map_map, ← top_comap, AddMonoidHom.comp_neg]; rfl) T.variety.polytope
  obtain ⟨⟨k, _, old⟩, ⟨M, _, new⟩, K, _, s⟩ := And.intro T.variety.exists_gauge (And.intro (T.variety.exists_below T.variety.holds_right 𝓗.isUnits) (JointVariety.exists_size 𝓗))
  refine ⟨A, a, big, ⟨k, _, fun φ => l (add_nonneg (Test.gauge_nonneg ..) (Test.gauge_nonneg ..)) (old φ)⟩, _, fun φ => l (M := M * K) φ.val.chebNorm_nonneg ?_⟩
  have := φ.val.chebNorm_nonneg
  exact mul_assoc M K _ ▸ new (χ := ((0, φ), 0)) (fun a => by simpa using T.variety.mono_right a) (by positivity) (s φ)

theorem _root_.FormsAsCovers.Summit.Total.Core.livesOn_good : LivesOn T.count.numbers (Over.val '' {q | q.1 ∈ good n (radius n)}) :=
  have := T.variety.algebra
  (T.variety.sized S.steady).livesOn <| (livesOn_over hi two T (f := .id _) Joined.two_mul_frank (fun U A φ u a l H k => by
    simpa using (transfers_compositum T.source.𝓚 T.count.𝓢 T.count.dim Joined.two_mul_frank).comap _ φ u a l (k.map (Total.exponent 𝓖 𝓗 S)))
    (livesOn_round T)).mono fun _ ⟨⟨p, r, e⟩, h⟩ => ⟨p, h p r e, e⟩

end FormsAsCovers.Summit.Square
