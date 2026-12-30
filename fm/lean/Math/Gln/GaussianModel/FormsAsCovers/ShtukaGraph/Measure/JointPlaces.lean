import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets
import Gln.GaussianModel.AllRanks.VarietyProperties.Positivity

namespace FormsAsCovers.Graph
open Grand Grand.Place Grand.Limit Filter Topology
open Limit.Build (HasOrder maj size)
open Chow (of)
noncomputable section
variable {n k : ℕ}

namespace Measure

structure Orders (n k : ℕ) where
  (weak strong : ℕ)
  le : weak ≤ strong
  approx : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ c : Chain n, HasOrder weak c → |maj strong c - Δ c.val| ≤ ε * maj weak c
  major : ∃ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) ∧ ∀ {c : Chain n} {m}, c.HasMajorant φ m → HasOrder weak c ∧ 1 * maj weak c ≤ m

@[irreducible] def orders (n k : ℕ) : Orders n k := Classical.choice <|
  let ⟨w, h⟩ := (Export.exists_majorant n k).exists; let ⟨s, l, a⟩ := Build.exists_approx n w; ⟨w, s, l, a, h 1 le_rfl⟩

section
variable {E P : Type} [AddCommGroup E] {val : P → Val E} {h w u v : P → ℝ}

variable (val w) in
def IsLimit (u : P → ℝ) : Prop := ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |u p - Δ (val p)| ≤ ε * w p

abbrev divisors [Module ℝ E] [Nonempty P] (pos : ∀ p, 0 < h p) (le : ∀ p, h p ≤ w p) (smul : ∀ p (c : ℝ) φ, val p (c • φ) = c * val p φ)
    (limit : IsLimit val w h) (bound : ∀ φ, ∃ M, ∀ p, |val p φ| ≤ M * h p) : Divisors P where
  majorant := h
  units := LinearMap.range (LinearMap.pi fun p => (⟨val p, smul p⟩ : E →ₗ[ℝ] ℝ))
  cone := {u | IsLimit val w u ∧ ∃ M, ∀ p, |u p| ≤ M * h p}
  nonempty := ‹_›
  majorant_pos := pos
  majorant_mem := ⟨limit, 1, fun p => by simp [abs_of_pos (pos p)]⟩
  unit_mem := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨fun ε e => ⟨_, isPolytope_unit φ, fun p => (dist_self (val p φ)).trans_le (mul_pos e ((pos p).trans_le (le p))).le⟩, bound φ⟩
  exists_le h := h.2
  add_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε e => let ⟨_, x, y⟩ := a _ (half_pos e); let ⟨_, x', y'⟩ := a' _ (half_pos e)
    ⟨_, x.add x', fun p => (dist_add_add_le (u p) (v p) _ _).trans ((add_le_add (y p) (y' p)).trans_eq (by ring))⟩,
    M + M', fun p => (abs_add_le (u p) (v p)).trans (by linarith [b p, b' p])⟩
  smul_mem := fun {u c} z ⟨a, M, b⟩ => ⟨fun ε e => by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e c
    obtain ⟨_, ⟨s, n, rfl⟩, y⟩ := a δ d
    refine ⟨_, .fun_finsetSup' n fun φ _ => isPolytope_unit (c • φ), fun p => ?_⟩
    have := (pos p).trans_le (le p)
    simp only [smul, ← Finset.mul₀_sup' z, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg z]
    grw [← l, mul_assoc]; gcongr; exact y p, c * M, fun p => by simpa [abs_of_nonneg z, mul_assoc] using mul_le_mul_of_nonneg_left (b p) z⟩
  sup_mem := fun {u v} ⟨a, M, b⟩ ⟨a', M', b'⟩ => ⟨fun ε e => let ⟨_, x, y⟩ := a _ e; let ⟨_, x', y'⟩ := a' _ e
    ⟨_, x.sup x', fun p => (abs_max_sub_max_le_max ..).trans (max_le (y p) (y' p))⟩,
    M + M', fun p => abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (by linarith [b p, b' p]))⟩
  limit_mem {u} k := by
    refine ⟨fun ε z => ?_, let ⟨v, ⟨_, M, b⟩, e⟩ := k 1 one_pos; ⟨M + 1, fun p => by linarith [b p, e p, abs_sub_abs_le_abs_sub (u p) (v p)]⟩⟩
    obtain ⟨v, ⟨a, -⟩, e⟩ := k _ (half_pos z)
    obtain ⟨Δ, x, y⟩ := a _ (half_pos z)
    exact ⟨Δ, x, fun p => (abs_sub_le _ (v p) _).trans (by nlinarith [e p, y p, le p])⟩
end

variable [HasField n]

variable (k) in
@[ext] structure Place (S : Set (Pair n)) where
  pair : Pair n
  mem : pair ∈ S
  chain : HasOrder (orders n k).weak pair.chain
  det : HasOrder (orders (base n) k).weak pair.det
  ne_zero : pair.val ≠ 0

namespace Place
variable {S : Set (Pair n)} (p : Place k S)

def weak : ℝ := maj (orders n k).weak p.pair.chain + maj (orders (base n) k).weak p.pair.det

def strong : ℝ := maj (orders n k).strong p.pair.chain + maj (orders (base n) k).strong p.pair.det

theorem chain' : HasOrder (orders n k).strong p.pair.chain := (p.chain.mono (orders n k).le).1

theorem det' : HasOrder (orders (base n) k).strong p.pair.det := (p.det.mono (orders _ k).le).1

theorem abs_chain_le {φ r} (s : size (orders n k).strong φ ≤ r) : |p.pair.chain.val φ| ≤ r * p.strong :=
  (p.chain'.abs_le s).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.det'.nonneg) ((Build.size_nonneg ..).trans s))

theorem abs_det_le {φ r} (s : size (orders (base n) k).strong φ ≤ r) : |p.pair.det.val φ| ≤ r * p.strong :=
  (p.det'.abs_le s).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.chain'.nonneg) ((Build.size_nonneg ..).trans s))

theorem abs_val_le (φ : Joint n) : |p.pair.val φ| ≤ (size (orders n k).strong φ.1 + size (orders (base n) k).strong φ.2) * p.strong :=
  ((abs_add_le ..).trans (add_le_add (p.abs_chain_le le_rfl) (p.abs_det_le le_rfl))).trans_eq (add_mul ..).symm

instance [Nonempty (Place k S)] : Divisors (Place k S) := divisors (val := fun p : Place k S => p.pair.val) (h := strong) (w := weak)
  (fun p => (add_nonneg p.chain'.nonneg p.det'.nonneg).lt_of_ne' fun z : p.strong = 0 => p.ne_zero (AddMonoidHom.ext fun φ => by simpa [z] using p.abs_val_le φ))
  (fun p => add_le_add (p.chain.mono (orders n k).le).2 (p.det.mono (orders _ k).le).2)
  (fun p c φ => (congrArg₂ (· + ·) (p.pair.chain.G.map_smul c φ.1.val) (p.pair.det.G.map_smul c φ.2.val)).trans (mul_add c ..).symm)
  (fun ε e => let ⟨_, a, x⟩ := (orders n k).approx ε e; let ⟨_, b, y⟩ := (orders (base n) k).approx ε e
    ⟨_, (a.comp (.inl _ _)).add (b.comp (.inr _ _)), fun p => (dist_add_add_le (E := ℝ) ..).trans <| by
      simpa [Pair.val, weak, mul_add, Real.dist_eq] using add_le_add (x _ p.chain) (y _ p.det)⟩)
  fun φ => ⟨_, (abs_val_le · φ)⟩

end Place
end Measure

variable [HasField n] {Y : Numbers (Joint n) (2 * frank n)} {S : Set (Pair n)}

def Sized (Y : Numbers (Joint n) (2 * frank n)) : Prop := ∃ Q, IsPolytope Q ∧ 0 < Y.num (of Q ^ (2 * frank n)) ∧
  (∃ k C, ∀ φ : Joint n, Below Y (2 * frank n - 1) Q (fun G => |G φ|) (C * φ.gauge k)) ∧
    ∃ C, ∀ φ : Exponent (base n), Below Y (2 * frank n - 1) Q (fun G => |G (0, φ)|) (C * φ.val.chebNorm)

structure Realises (P : Type) [PairPlaces n P] (Y : Numbers (Joint n) (2 * frank n)) (S : Set (Pair n)) : Prop where
  mem (p : P) : pair p ∈ S
  injective : Function.Injective (pair : P → Pair n)
  computes : Computes Y fun p : P => (pair p).val
  lives {T : Set (Pair n)} : (∀ᶠ p in almost P, pair p ∈ T) → LivesOn Y (Pair.val '' T)
  symmetry : ∃ K : ℕ, ∀ {R γ γ'} {f : Pair n → Pair n}, Stretches R γ → Stretches R γ' → Set.MapsTo f S S →
    (∀ p φ, (f p).chain.val φ = p.chain.val (γ φ)) → (∀ p φ, (f p).det.val φ = p.det.val (γ' φ)) →
      ∃ F : P → P, (∀ p, pair (F p) = f (pair p) ∧ majorant (F p) ≤ R ^ K * majorant p) ∧ ∀ {u : P → ℝ}, IsConvex u → IsConvex fun p => u (F p)

open _root_.FormsAsCovers.Graph.Measure (orders) in
theorem Sized.exists_places (s : Sized Y) (h : LivesOn Y (Pair.val '' S)) : ∃ (P : Type) (_ : PairPlaces n P), Realises P Y S := by
  obtain ⟨Q, q, big, ⟨k, C, below⟩, C', cheb⟩ := s
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by have := fieldRank_pos n; omega
  obtain ⟨φ, j, w⟩ : ∃ φ, IsMajorant Y (2 * frank n - 1) Q φ ∧ ∀ (p : Pair n) u, HasSum (fun i => |p.val (φ i)|) u → HasOrder (orders n k).weak p.chain ∧
      HasOrder (orders (base n) k).weak p.det ∧ maj (orders n k).weak p.chain + maj (orders (base n) k).weak p.det ≤ u := by
    obtain ⟨φ, s, a⟩ := (orders n k).major
    obtain ⟨ψ, t, b⟩ := (orders (base n) k).major
    let χ : ℕ ⊕ ℕ → Joint n := Sum.elim (φ ·, 0) (0, ψ ·)
    let e := Equiv.natSumNatEquivNat.symm
    have z (m) : (0 : Exponent m).gauge k = 0 := by simpa [Exponent.gauge] using Test.gauge_smul (0 : ℝ) (0 : Test (Fin m) ℝ) k
    refine ⟨χ ∘ e, ⟨q, _, (e.summable_iff (f := fun i => C * (χ i).gauge k)).2 (.mul_left _ (.sum _ ?_ ?_)), fun _ => below _⟩, fun p u h => ?_⟩
    · simpa [Function.comp_def, χ, Joint.gauge, z]
    · simpa [Function.comp_def, χ, Joint.gauge, z]
    replace h := (e.hasSum_iff (f := fun i => |p.val (χ i)|)).1 h
    obtain ⟨x, l⟩ := h.summable.comp_injective Sum.inl_injective
    obtain ⟨y, r⟩ := h.summable.comp_injective Sum.inr_injective
    replace a := @a p.chain x (l.congr_fun (by simp [χ, Pair.val]))
    replace b := @b p.det y (r.congr_fun (by simp [χ, Pair.val]))
    exact ⟨a.1, b.1, by linarith [a.2, b.2, h.unique (l.sum r)]⟩
  have lives : LivesOn Y (.range fun p : Measure.Place k S => p.pair.val) := (h.summable j dim).mono <| by
    rintro _ ⟨⟨p, m, rfl⟩, z, u, s⟩; exact ⟨⟨p, m, (w p u s).1, (w p u s).2.1, z⟩, rfl⟩
  have : Nonempty (Measure.Place k S) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := exists_nonneg q
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef q) (2 * frank n - 1))
    simp [e, ← pow_succ', ← dim, big.ne'] at this
  let M : Measure.Model (Measure.Place k S) Y (2 * frank n - 1) Q := ⟨(·.pair.val), (·.weak), dim, .rfl,
    fun p => add_le_add (p.chain.mono (orders n k).le).2 (p.det.mono (orders _ k).le).2, (·.1), lives, φ, j, fun p u s => (w _ u s).2.2⟩
  let _ : Module ℚ (Joint n) := .compHom _ (algebraMap ℚ ℝ)
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  have chains {m} [HasField m] {c : Measure.Place k S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, p.pair.val φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * p.strong) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  refine ⟨Measure.Place k S, {
    toMeets := Λ.meets
    pair := (·.pair)
    chains := chains (·.pair.fixed) (fun ψ => ⟨(ψ, 0), by simp [Pair.val]⟩) fun p => p.abs_chain_le
    dets := chains (·.pair.det_fixed) (fun ψ => ⟨(0, ψ), by simp [Pair.val]⟩) fun p => p.abs_det_le
    exists_exponent := fun ⟨φ, e⟩ => ⟨φ, congrFun e.symm⟩
    size := fun c => let ⟨K, b⟩ := Λ.size c; ⟨|C'| * K, fun φ => by
      have o := φ.val.chebNorm_nonneg
      rw [mul_right_comm, show (fun p : Measure.Place k S => |p.pair.det.val φ|) = fun p => |M.val p (0, φ)| by simp [M, Pair.val]]
      exact b ((cheb φ).mono q (by grw [← le_abs_self C'])) (by positivity)⟩ }, ?_⟩
  refine @Realises.mk _ _ _ (_) _ _ (·.mem) (fun _ _ => Measure.Place.ext) Λ.computes
    (fun h => (Λ.livesOn h).mono (Set.image_subset_iff.2 fun _ m => ⟨_, m, rfl⟩)) ⟨(orders n k).strong + (orders (base n) k).strong + 1, ?_⟩
  intro R γ γ' f a b maps e e'
  have map {m s} {c c' : Chain m} {γ} (a : Stretches R γ) (e : ∀ φ, c'.val φ = c.val (γ φ)) (h : HasOrder s c) : HasOrder s c' ∧ maj s c' ≤ R ^ (s + 1) * maj s c :=
    h.map fun φ l => ⟨_, (a.le s φ).trans (mul_le_of_le_one_right (by have := a.1; positivity) l), e φ⟩
  have le {s t} (p : Pair n) (x : HasOrder s p.chain) (y : HasOrder t p.det) (l : s ≤ (orders n k).strong) (l' : t ≤ (orders (base n) k).strong) :
      maj s (f p).chain + maj t (f p).det ≤ R ^ ((orders n k).strong + (orders (base n) k).strong + 1) * (maj s p.chain + maj t p.det) := by
    have := a.1; have := x.nonneg; have := y.nonneg
    grw [(map a (e p) x).2, (map b (e' p) y).2, mul_add]
    gcongr <;> first | assumption | omega
  have val (p) : (f p).val = p.val.comp (γ.prodMap γ') := AddMonoidHom.ext fun φ => congrArg₂ (· + ·) (e p φ.1) (e' p φ.2)
  refine ⟨fun p => ⟨f p.pair, maps p.mem, (map a (e _) p.chain).1, (map b (e' _) p.det).1, fun z => p.ne_zero (AddMonoidHom.ext fun φ => ?_)⟩,
    fun p => ⟨rfl, le _ p.chain' p.det' le_rfl le_rfl⟩, fun {u} c => ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨x, i⟩ := a.onto p.pair.chain φ.1
    obtain ⟨y, j⟩ := b.onto p.pair.det φ.2
    exact (congrArg₂ (· + ·) i j).symm.trans (DFunLike.congr_fun ((val _).symm.trans z) (x, y))
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z (R ^ ((orders n k).strong + (orders (base n) k).strong + 1))
    obtain ⟨Δ, r, near⟩ := c.1 δ d
    refine ⟨_, r.comp (γ.prodMap γ'), fun p => ?_⟩
    simp only [← val]
    exact (near _).trans ((mul_le_mul_of_nonneg_left (le _ p.chain p.det (orders n k).le (orders _ k).le) d.le).trans
      (by rw [← mul_assoc, mul_comm δ]; exact mul_le_mul_of_nonneg_right l.le (M.pos p).le))
  obtain ⟨B, z, l⟩ := c.isDivisor.exists_le
  exact ⟨B * _, fun p => (l _).trans ((mul_le_mul_of_nonneg_left (le _ p.chain' p.det' le_rfl le_rfl) z.le).trans_eq (mul_assoc ..).symm)⟩

theorem Sized.discard (s : Sized Y) (h : LivesOn Y (.range Pair.val)) (null : ∀ (P : Type) [PairPlaces n P], ∀ᶠ p in almost P, pair p ∈ S) :
    LivesOn Y (Pair.val '' S) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P Y S := by
  obtain ⟨P, _, r⟩ := s.exists_places (S := .univ) (by simpa)
  exact ⟨r.lives (null P), s.exists_places (r.lives (null P))⟩

end
end FormsAsCovers.Graph
