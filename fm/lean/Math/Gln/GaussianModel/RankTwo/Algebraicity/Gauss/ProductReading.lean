import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HeightTests
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.SubsheafFlags
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Defs

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf BlindNearClassOrthogonality
open scoped RealInnerProductSpace

variable {L M N : Ground} {ι : Type} [Finite ι] {d : L.Hom M} {W : M.S.Prim} {V V' : N.S.Prim} {ε : ℝ}

theorem Testable.emb {φ : Spot M ι → ℝ} (h : Testable d φ) (p : Spot M ι) (σ : p.A.Hom N) : φ ⟨N, σ.comp p.f, σ.emb p.b⟩ = φ p := eq_of_forall_dist_le fun ε e => by
  obtain ⟨ψ, ⟨β, _, Z, Z', a, m⟩, C, -, h⟩ := h _ (half_pos e)
  have t (Z : M.k.Sub (β × ι)) : Spot.test ⟨N, σ.comp p.f, σ.emb p.b⟩ Z = p.test Z := (congrArg rk (by simp)).trans (σ.emb.rk_eq _)
  refine (dist_triangle_right _ _ (C * ψ p)).trans ((add_le_add ?_ (h p)).trans (add_halves ε).le)
  simpa only [m, t, Real.dist_eq] using h ⟨N, σ.comp p.f, σ.emb p.b⟩

variable (d) in
def splitting : Set M.S.SystemClass₂ := closure {γ | ∃ α β, Nef α ∧ Nef β ∧ d.cl β - α = γ}

theorem splitting_add {γ γ'} (h : γ ∈ splitting d) (k : γ' ∈ splitting d) : γ + γ' ∈ splitting d :=
  map_mem_closure₂ continuous_add h k fun _ ⟨_, _, a, b, e⟩ _ ⟨_, _, a', b', e'⟩ => ⟨_, _, a.add a', b.add b', by rw [map_add, add_sub_add_comm, e, e']⟩

theorem splitting_smul {γ} {t : ℝ} (h : γ ∈ splitting d) (p : 0 ≤ t) : t • γ ∈ splitting d :=
  map_mem_closure (continuous_const_smul t) h fun _ ⟨_, _, a, b, e⟩ => ⟨_, _, a.smul p, b.smul p, by rw [map_smul, ← smul_sub, e]⟩

theorem splitting_degrees {γ} (h : γ ∈ splitting d) (a) : (a, γ.2) ∈ splitting d := by
  convert splitting_add h (subset_closure ⟨_, _, M.S.nef_rulings (negPart_nonneg (a - γ.1)), L.S.nef_rulings (posPart_nonneg (a - γ.1)), rfl⟩) using 1
  rw [cl_rulings]; ext1 <;> simp

variable (d) in
def Splits (W : M.S.Prim) : Prop := ∀ a (t : ℝ), (a, t • W) ∈ splitting d

theorem splits_of_mem {a b} (h : (a, W) ∈ splitting d) (k : (b, -W) ∈ splitting d) : Splits d W := fun c t => by
  obtain p | p := le_total 0 t
  · exact splitting_degrees (splitting_smul h p) c
  · simpa using splitting_degrees (splitting_smul k (neg_nonneg.2 p)) c

theorem Splits.add {W'} (h : Splits d W) (k : Splits d W') : Splits d (W + W') := fun a t => by simpa using splitting_add (h a t) (k 0 t)

theorem splits_prim (d : L.Hom M) (D) : Splits d (d.prim D) := by
  induction D using Prim.induction with
  | closed => simp only [Splits, Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure.preimage (by fun_prop)
  | of X => exact splits_of_mem (subset_closure ⟨_, _, .zero, nef_cls X, sub_zero _⟩) (subset_closure ⟨_, _, d.change.nef (nef_cls X), .zero, (congrArg (· - _) (map_zero _)).trans (zero_sub _)⟩)
  | add _ _ h k => simpa using h.add k
  | smul s _ h => exact fun a t => by simpa [mul_smul] using h a (t * s)

theorem splits_of_true {D} (t : IsTrue (W + d.prim D)) : Splits d W := by
  obtain ⟨a, p, q⟩ := t
  simpa using (splits_of_mem (W := W + d.prim D) (a := -a) (b := -a) (subset_closure ⟨_, _, q, .zero, by simp⟩) (subset_closure ⟨_, _, p, .zero, by simp⟩)).add (splits_prim d (-D))

variable (d W) in
def Readable (V : N.S.Prim) : Prop := ∀ ε > 0, ∃ (ι : Type) (_ : Finite ι) (G : (Fun N.k).Sub ι), N.S.V.field G ∧ ∃ δ > 0,
  ∀ {κ : Type} [Finite κ] {R : (Fun L.k).Sub κ} (g) {U : Set Site}, L.S.V.field R → U.Countable → ∃ (φ : _) (P : Set Site), Testable d φ ∧ P.Countable ∧ Disjoint U P ∧
    (∀ (p : Spot M κ) (σ : N.Hom p.A), On Pᶜ p.b → dist (Fun.map σ.emb G) ((p.restrict d).formula R g) ≤ δ → |φ p - ⟪σ.prim V, p.f.prim W⟫| ≤ ε) ∧
    ∀ {B : Ground} {i : L.Hom B} (q : Pair i d), (∀ V, q.inner V W = 0) → ∀ b, On Pᶜ b → φ ⟨q.Ω, q.right, q.left.emb b⟩ ≤ ε

theorem Readable.add (h : Readable d W V) (k : Readable d W V') : Readable d W (V + V') := fun ε e => by
  obtain ⟨_, _, G, f, δ, p, h⟩ := h _ (half_pos e)
  obtain ⟨_, _, G', f', δ', p', k⟩ := k _ (half_pos e)
  refine ⟨_, inferInstance, _, Class.prod _ f f', _, lt_min p p', fun g U r u => ?_⟩
  obtain ⟨φ, P, t, c, o, a, z⟩ := h (.comp .fst g) r u
  obtain ⟨φ', P', t', c', o', a', z'⟩ := k (.comp .snd g) r u
  refine ⟨_, _, t.add t', c.union c', o.union_right o', fun p σ b n => ?_, fun q s b o => by linarith [z q s b (by sites), z' q s b (by sites)]⟩
  grw [map_add, inner_add_left, add_sub_add_comm, abs_add_le, a p σ (by sites), a' p σ (by sites), add_halves]
  · simpa [Spot.formula, Lin.Sub.map_map] using (dist_map_le .snd ..).trans (le_min_iff.1 n).2
  · simpa [Spot.formula, Lin.Sub.map_map] using (dist_map_le .fst ..).trans (le_min_iff.1 n).1

theorem isClosed_readable : IsClosed {V : N.S.Prim | Readable d W V} := isClosed_of_closure_subset fun V h ε e => by
  obtain ⟨s, p, small⟩ := exists_pos_mul_lt (half_pos e) ‖W‖
  obtain ⟨V', h, near⟩ := Metric.mem_closure_iff.1 h s p
  obtain ⟨ι, _, G, f, δ, p, h⟩ := h _ (half_pos e)
  refine ⟨ι, ‹_›, G, f, δ, p, fun g U r u => ?_⟩
  obtain ⟨φ, P, t, c, o, a, z⟩ := h g r u
  refine ⟨φ, P, t, c, o, fun p σ b n => ?_, fun q s b o => by linarith [z q s b o]⟩
  grw [_root_.abs_sub_le _ ⟪σ.prim V', p.f.prim W⟫, a p σ b n, ← inner_sub_left, ← map_sub, abs_real_inner_le_norm, LinearIsometry.norm_map, LinearIsometry.norm_map, ← dist_eq_norm', near]
  linarith

theorem Splits.readable_poles (w : Splits d W) {Y : (Fun N.k).Sub Unit} (y : N.S.V.Subsheaf Y) (t : ℝ) : Readable d W (t • (N.S.poles Y).2) := fun ε e => by
  obtain ⟨s, s0, small⟩ := exists_pos_mul_lt (half_pos e) (14 * ‖N.S.poles Y‖ + 1)
  obtain ⟨_, ⟨α, β, a, b, rfl⟩, near⟩ := Metric.mem_closure_iff.1 (w ((5 * s) • 1) (t / 2)) s s0
  have gap {A : Ground} (f : M.Hom A) {γ} := margin (γ := γ) (α := α + (0, (t / 2) • W)) (β := d.cl β) (s := s) f
    (by rw [dist_eq_norm', sub_sub] at near; simpa [add_assoc] using near.le)
  have val {A : Ground} (f : M.Hom A) (γ) : dot (f.cl (α + (0, (t / 2) • W))) γ = dot (f.cl α) γ - t * ⟪γ.2, f.prim W⟫ := by
    simp [dot, inner_add_left, inner_smul_left, real_inner_comm (f.prim W)]; ring
  simp only [val, ← Ground.Hom.cl_comp] at gap
  obtain ⟨η, e0, e1, e2, e3⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ s ∧ η * (‖α‖ + ‖β‖ + 4 * ‖N.S.poles Y‖ + 6) ≤ ε / 2 :=
    ⟨min 1 (min s (ε / 2 / (‖α‖ + ‖β‖ + 4 * ‖N.S.poles Y‖ + 6))), by positivity, by simp, by simp, (le_div_iff₀ (by positivity)).1 (by simp)⟩
  obtain ⟨K, k, amp⟩ := N.amplify y e0
  obtain ⟨C, c, h⟩ := exists_gauge d a e0 (K := K * (‖α‖ + ‖β‖ + 1)) (by positivity)
  have c0 : 0 < C := lt_of_lt_of_le (by positivity) c
  obtain ⟨C', c', h'⟩ := exists_gauge L.id b e0 c0
  obtain ⟨u, ⟨G, (amp : Amplifies η K u _ G)⟩, u0, h, h'⟩ := (amp.and_eventually ((eventually_gt_atTop 0).and (h.and h'))).exists
  refine ⟨_, inferInstance, G, amp.1.1, η / C', div_pos e0 (c0.trans_le c'), fun {κ _ R} g U r count => ?_⟩
  obtain ⟨φ, P, x, n, o, h⟩ := h g r count
  obtain ⟨ψ, P', x', n', o', h'⟩ := h' g r count
  replace h' (p : Spot L κ) (o : On P'ᶜ p.b) : Gauges (p.f.cl β) η C C' u (ψ p) (p.formula R g) := h' p o
  refine ⟨_, _, x.add (x'.restrict d (-1)), n.union n', o.union_right o', fun p σ off near => ?_, fun {B i} q blind z off => ?_⟩
  · rw [le_div_iff₀' (c0.trans_le c')] at near
    have i := abs_le.1 ((h p (by sites)).abs_sub_le amp σ (p.f.change.nef a) u0 e0.le e1 k.le (by rw [norm_cl]; gcongr; linarith [norm_nonneg β]) c (near.trans' (by gcongr)))
    have j := abs_le.1 ((h' (p.restrict d) (On.mono off (by simp))).abs_sub_le amp σ (IsChange.nef _ b) u0 e0.le e1 k.le (c.le.trans' (by rw [norm_cl]; gcongr; linarith [norm_nonneg α])) c' near)
    have m := gap p.f (γ := σ.cl _) (σ.change.nef (nef_poles Y))
    simp only [norm_cl, IsChange.cl_snd] at i j m
    rw [map_smul, real_inner_smul_left, abs_le]
    constructor <;> linarith [i.1, i.2, j.1, j.2, m.1, m.2, mul_nonneg s0.le (norm_nonneg (N.S.poles Y))]
  have eq : ψ (Spot.restrict ⟨q.Ω, q.right, q.left.emb z⟩ d) = ψ ⟨B, i, z⟩ := by rw [← x'.emb ⟨B, i, z⟩ q.left]; simp only [q.comm]
  have le : u * φ ⟨q.Ω, q.right, q.left.emb z⟩ - η * u ≤ u * ψ ⟨B, i, z⟩ := (h' ⟨B, i, z⟩ (On.mono off (by simp))).lower.trans' <| le_ciInf fun X => by
    have i := (h ⟨q.Ω, q.right, q.left.emb z⟩ (q.left.emb.on (On.mono off (by simp)))).upper (q.left.change.subsheaf X.2)
    have m := (gap q.right (q.left.change.nef (nef_poles X.1))).1
    have f : (Spot.restrict ⟨q.Ω, q.right, q.left.emb z⟩ d).formula R g = Fun.map q.left.emb (Spot.formula ⟨B, ‹_›, z⟩ R g) := by
      obtain ⟨R, _, rfl⟩ := exists_ultralimit_eq R
      simp only [Spot.formula, ← q.comm]; simp
    rw [f, Emb.dist_eq, ← q.left.change.cl_poles X.2] at i
    rw [← q.comm, Ground.Hom.cl_comp, IsChange.dot_cl, show ⟪(q.left.change.cl (B.S.poles X.1)).2, _⟫ = 0 from blind _] at m
    linear_combination i + m + ‖q.left.change.cl (B.S.poles X.1)‖ * e2
  rw [eq]
  exact le_of_mul_le_mul_left (by linear_combination le + u * (e2 + small.le + e.le / 2 + 14 * s * norm_nonneg (N.S.poles Y))) u0

theorem Splits.readable (w : Splits d W) (V : N.S.Prim) : Readable d W V := by
  suffices ∀ t : ℝ, Readable d W (t • V) by simpa using this 1
  induction V using Prim.induction with
  | closed => rw [Set.ofPred_forall]; exact isClosed_iInter fun t => isClosed_readable.preimage (continuous_const_smul t)
  | add _ _ h k => exact fun t => by simpa using (h t).add (k t)
  | smul s _ h => exact fun t => by simpa [mul_smul] using h (t * s)
  | of X =>
    intro t
    by_cases x : N.S.Fixed X
    · obtain ⟨C, A, rfl⟩ := X.exists_rep
      obtain ⟨c, a, p, s⟩ := fixed_sys.1 x
      simpa [poles_kernel c a, smul_smul, p.ne'] using w.readable_poles s (t / exc C A)
    · simpa [cls_of_not x] using w.readable_poles (N := N) (Class.top _) 0

theorem Splits.exists_tests_of_splits {K : Ground} (w : Splits d W) (j : K.Hom N) (f : K.Hom L) (V) (e : 0 < ε) :
    ∃ (m n : ℕ) (b : N.k.Sub (Fin n)) (Z Z' : _) (c C : ℝ), 0 ≤ C ∧ letI φ (p : Spot M (Fin n)) := c + C * (p.test (β := Fin m) (d.emb Z) - p.test (β := Fin m) Z')
      (∀ p : Pair j (d.comp f), |p.inner V W - φ ⟨p.Ω, p.right, p.left.emb b⟩| ≤ ε) ∧ ∃ S : Set Site, S.Countable ∧ On Sᶜ b ∧
        ∀ {B : Ground} {i : L.Hom B} (q : Pair i d), (∀ V, q.inner V W = 0) → ∀ b, On Sᶜ b → φ ⟨q.Ω, q.right, q.left.emb b⟩ ≤ ε := by
  obtain ⟨ι, _, G, y, δ, d0, h⟩ := w.readable V _ (half_pos e)
  obtain ⟨n, b, R, g, r, near⟩ := exists_near_formula j y d0
  obtain ⟨U, u, on⟩ := GaussianFoundations.exists_on b
  obtain ⟨φ, P, t, count, off, a, z⟩ := h g (f.change.field_eq ▸ fieldOver_map r) u
  obtain ⟨m, Z, Z', c, C, c0, t⟩ := t.exists_fin (half_pos e)
  replace on : On Pᶜ b := by sites
  refine ⟨m, n, b, Z, Z', c, C, c0, fun p => ?_, P, count, on, fun q s b o => by linarith [z q s b o, (abs_le.1 (t ⟨q.Ω, q.right, q.left.emb b⟩)).1]⟩
  refine (dist_triangle_left (α := ℝ) ..).trans ((add_le_add (a ⟨p.Ω, p.right, p.left.emb b⟩ p.left (p.left.emb.on on) ?_) (t _)).trans (add_halves ε).le)
  rw [← (Fun.map p.left.emb).dist_eq] at near
  obtain ⟨R, _, rfl⟩ := exists_ultralimit_eq R
  have comm n : p.left.emb (j.emb (R n)) = p.right.emb (d.emb (f.emb (R n))) := congrArg (·.emb (R n)) p.comm
  exact near.trans_eq' (congrArg _ (by simp [Spot.formula, comm]))

end RankTwoForms.Algebraicity₂.Gauss
