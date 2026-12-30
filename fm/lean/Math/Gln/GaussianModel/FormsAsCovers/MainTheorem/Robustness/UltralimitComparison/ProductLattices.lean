import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLimitModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.OddVectors

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Topology Model.Over MulOpposite Submodule
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (Rk Gauge move moveHom lies_move)
open scoped ENNReal
variable {P I K Ω : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {distant : Bool} (Z : Widths X distant) (Q : ℕ → P → ℝ) (c : LevelIndexing I) [OpField K] [Consts K X.self.Fn]
local notation "𝔽" => X.self.Fn

structure Widths.Volumes (𝒰 : Ultrafilter I) (size : (P → ℝ) → I → ℝ≥0∞) (e : ℕ) (m : ℝ≥0∞) : Prop where
  lower {t : ℚ} : 0 < t → m * .ofReal (t ^ e) ≤ ulim 𝒰 (c.row Q size t)
  upper {t : ℚ} : 0 ≤ t → Filter.Tendsto (fun ε : ℝ => ulim 𝒰 fun q => size ((t : ℝ) • Q (c.idx q) + ε • Z.W (c.idx q)) q) (𝓝[>] 0) (𝓝 (m * .ofReal (t ^ e)))

variable {Z Q c}

theorem Widths.Volumes.lattices [NeZero e] {𝒰 m} {S V : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] {ℓ : ∀ q, Gauge (S q)}
    {act : ∀ q, 𝔽 →+* Module.End (S q) (V q)} {Γ : (P → ℝ) → ∀ q, Submodule (S q) (V q)} (h : Z.Volumes Q c 𝒰 (fun D q => ℓ q (Γ D q) ⊥) e m) (fin : m ≠ ∞) (pos : 0 ≤ Q)
    (runs : c.Runs 𝒰) (maps : ∀ {D D' s q}, s ∈ X.self.secs D → ∀ ξ ∈ Γ D' q, act q s ξ ∈ Γ (D + D') q) :
    Z.Lattices Q c 𝒰 ℓ act Γ ∧ ∀ t, ulim 𝒰 (fun q => ℓ q (c.row Q Γ t q) ⊥) = m * .ofReal (max (t : ℝ) 0 ^ e) := by
  have mono {D D'} (l : D ≤ D') (q) : Γ D q ≤ Γ D' q := fun ξ m => by simpa using maps (IsCleared.sections_le_of_le (sub_nonneg.2 l) (emb_const_mem_sections (Y := X.self) 1)) ξ m
  have le {ε : ℝ} (p : 0 < ε) (D q) := mono (le_add_of_nonneg_right (a := D) (smul_nonneg p.le (Z.nonneg (c.idx q)))) q
  have up (t : ℚ) (D q) := mono (add_le_add_left (smul_le_smul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.2 (le_max_left t 0)) (pos (c.idx q))) D) q
  have size (t : ℚ) : ulim 𝒰 (fun q => ℓ q (c.row Q Γ t q) ⊥) = m * .ofReal ((max t 0 : ℚ) ^ e) := by
    refine (ge_of_tendsto (h.upper (le_max_right t 0)) (eventually_nhdsWithin_of_forall fun ε p => ultralimit_mono₂ fun q => (ℓ q).mono_left ((le p ..).trans (up ..)))).antisymm ?_
    obtain p | p := le_or_gt t 0; · simp [p, NeZero.ne e]
    rw [max_eq_left p.le]; exact h.lower p
  refine ⟨⟨runs, maps, fun t => by rw [size]; finiteness, fun t δ z => ?_⟩, by simpa using size⟩
  obtain ⟨ε, lt, p⟩ := (((h.upper (le_max_right t 0)).eventually_lt_const (ENNReal.lt_add_right (by finiteness) z.ne')).and self_mem_nhdsWithin).exists
  replace lt := (ultralimit_add₂.ge.trans (ultralimit_mono₂ fun q => ((ℓ q).add_of_le (le p ..) bot_le).trans_le ((ℓ q).mono_left (up t ..)))).trans_lt lt
  rw [size, add_comm] at lt
  exact ⟨ε, p, (tendsto_ultralimit₂ ..).eventually_le_const (lt_of_add_lt_add_left lt)⟩

variable (S : Whole K X.self.Fn) (R N A : Type) [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] in
structure Times where
  y : S.Φ →+* Module.End R N
  x : 𝔽 →+* Module.End R A
  mul : S.U →+ N →ₗ[R] A
  x_mul (f u ξ) : mul (S.ρ (S.x f) u) ξ = x f (mul u ξ)
  mul_y (φ u ξ) : mul (op φ • u) ξ = mul u (y φ ξ)

namespace Times
variable {S : Whole K X.self.Fn} {R N A : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (τ : Times S R N A) (O : Set S.U) (T : Set Site)

variable (Ω) in
def pi : Times S R (Ω → N) (Ω → A) :=
  ⟨onColumns Ω τ.y, onColumns Ω τ.x, .mk' (τ.mul · |>.compLeft Ω) fun _ _ => by rw [map_add]; rfl, fun _ _ _ => funext fun _ => τ.x_mul .., fun _ _ _ => funext fun _ => τ.mul_y ..⟩

def act (J : Site ↪ Site) : 𝔽 →+* Module.End R A := τ.x.comp (moveHom J)

def prod (U : Submodule R N) (D : P → ℝ) : Submodule R A := span R {v | ∃ s ∈ X.self.secs D, Lies Tᶜ s ∧ ∃ u ∈ O, ∃ ξ ∈ U, τ.mul (S.ρ (S.x s) u) ξ = v}

variable {O T} {U U' : Submodule R N} {D D' : P → ℝ}

theorem prod_mono (l : D ≤ D') (k : U ≤ U' := by exact le_rfl) : τ.prod O T U D ≤ τ.prod O T U' D' :=
  span_mono fun _ ⟨s, m, a, u, b, ξ, i, e⟩ => ⟨s, IsCleared.sections_le_of_le l m, a, u, b, ξ, k i, e⟩

theorem maps {s} (m : s ∈ X.self.secs D) (off : Lies Tᶜ s) : τ.prod O T U D' ≤ (τ.prod O T U (D + D')).comap (τ.x s) := span_le.2 <| by
  rintro _ ⟨z, i, l, u, j, ξ, k, rfl⟩; exact subset_span ⟨_, mul_mem_sections_add m i, lies_both off l, u, j, ξ, k, by simp [τ.x_mul]⟩

theorem maps_all {s} (m : s ∈ X.self.secs D) (ξ) : ξ ∈ τ.prod O (S.J '' (even '' (even '' ∅))) U D' → (τ.act S.J).comp ev s ξ ∈ τ.prod O (S.J '' (even '' (even '' ∅))) U (D + D') :=
  fun k => mem_comap.1 (τ.maps (s := move S.J (move even s)) (move_mem_sections_of_mem S.J (move_mem_sections_of_mem even m)) ((OpField.lies _).mono (by simp)) k)

theorem prod_le_pi {V : Submodule R (Ω → N)} (l : V ≤ .pi .univ fun _ => U) : (τ.pi Ω).prod O T V D ≤ .pi .univ fun _ => τ.prod O ∅ U D := span_le.2 <| by
  rintro _ ⟨s, i, a, u, j, ξ, k, rfl⟩ ω m; exact subset_span ⟨s, i, a.mono (by simp), u, j, _, l k ω m, rfl⟩
end Times

variable {S : I → Whole K X.self.Fn} (O : ∀ i, Set (S i).U) {R N A : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, AddCommGroup (A q)]
  [∀ q, Module (R q) (A q)] (τ : ∀ q, Times (S q.1) (R q) (N q) (A q)) (T : Limit R) (base : ∀ i, Set (S i).Φ)

def Limit.IsNested : Prop := ∀ p : I × ℕ → Prop, (∀ᶠ i in T.𝒰.map Prod.fst, ∀ᶠ n in late, p (i, n)) → ∀ᶠ q in T.𝒰, p q

variable {T} in
theorem Limit.IsNested.ulim (h : T.IsNested) (f : I × ℕ → ℝ≥0∞) : ulim T.𝒰 f = ulim (T.𝒰.map Prod.fst) fun i => ulim late fun n => f (i, n) :=
  ultralimit_eq_iff_tendsto.2 (tendsto_nhds.2 fun _ o m => h _ (((tendsto_ultralimit₂ ..).eventually (o.eventually_mem m)).mono fun _ m => (tendsto_ultralimit₂ ..).eventually (o.eventually_mem m)))

structure IsSteady (V : Set Site) (U : ∀ q, Submodule (R q) (N q)) : Prop where
  finite : T.len U (fun _ => ⊥) ≠ ∞
  full (q) {a} : Lies ((S q.1).sites '' (Set.range (odd.trans (S q.1).J))ᶜ)ᶜ a → ∀ ξ ∈ U q, (τ q).y ((S q.1).j ((S q.1).small a)) ξ ∈ U q
  stable (i) : ∀ φ ∈ base i, Lies ((S i).sites '' ((S i).J '' (even '' (even '' V))))ᶜ φ → ulim late (fun n => T.ℓ (i, n) ((U _).map ((τ (i, n)).y φ)) (U _)) = 0
  flat (i) {D} : IsConvex D ∧ (S i).reach (Diagonal.secs X D) → ulim late (fun n => T.ℓ (i, n) ((τ (i, n)).prod (O i) ((S i).J '' (even '' (even '' V))) (U _) D) ⊥) =
    Rk ((S i).times (O i) (X.self.secs D)) ⊥ * ulim late fun n => T.ℓ (i, n) (U _) ⊥

abbrev lattice (V : Set Site) (U : ∀ q, Submodule (R q) (N q)) (D : P → ℝ) (q : I × ℕ) := (τ q).prod (O q.1) ((S q.1).J '' (even '' (even '' V))) (U q) D

def onFrames (i : I) : Set (S i).Φ := {φ ∈ base i | Lies ((S i).sites '' ((S i).J '' (even '' .range odd))) φ}

variable (Z c) in
abbrev pairs : Pairs (fun i => ((S i).plain (O i) (Z.width c i)).bimodule) R N A :=
  ⟨(τ · |>.y), fun q => ((τ q).act (S q.1).J).comp ev, (τ · |>.mul), fun q _ => (τ q).x_mul _, fun q _ => (τ q).mul_y _⟩

structure Widths.Reaches (Z : Widths X distant) (Q : ℕ → P → ℝ) (S : I → Whole K 𝔽) : Prop where
  convex (j) : IsConvex (Q j)
  reach (i j) {t ε : ℝ} : 0 ≤ t → 0 ≤ ε → (S i).reach (Diagonal.secs X (t • Q j + ε • Z.W j))

instance {S : I → Whole K 𝔽} : CoeFun (Z.Reaches Q S) fun _ => ∀ j, IsConvex (Q j) := ⟨Widths.Reaches.convex⟩

variable {O τ T base} {V : Set Site} {U : ∀ q, Submodule (R q) (N q)} {m : ℝ} (h : IsSteady O τ T base V U) (nested : T.IsNested) (convex : Z.Reaches Q S)
  (vol : Z.Volumes Q c (T.𝒰.map Prod.fst) (fun D i => Rk ((S i).times (O i) (X.self.secs D)) ⊥) e (.ofReal m))
include h nested convex vol

theorem IsSteady.volumes : Z.Volumes Q c.fst T.𝒰 (fun D q => T.ℓ q (lattice O τ V U D q) ⊥) e (.ofReal m * T.len U fun _ => ⊥) := by
  have key {D : I → P → ℝ} (k : ∀ i, IsConvex (D i) ∧ (S i).reach (Diagonal.secs X (D i))) (fin : ulim (T.𝒰.map Prod.fst) (fun i => Rk ((S i).times (O i) (X.self.secs (D i))) ⊥) ≠ ∞) :
      T.len (fun q => lattice O τ V U (D q.1) q) (fun _ => ⊥) = ulim (T.𝒰.map Prod.fst) (fun i => Rk ((S i).times (O i) (X.self.secs (D i))) ⊥) * T.len U fun _ => ⊥ := by
    have := h.finite
    simp only [Limit.len, nested.ulim, fun i => h.flat i (k i)] at this ⊢
    exact ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.mul (tendsto_ultralimit₂ ..) (.inr this) (tendsto_ultralimit₂ ..) (.inr fin))
  refine ⟨fun {t} p => ?_, fun {t} p => ?_⟩ <;> rw [mul_right_comm]
  · obtain ⟨ε, fin, z⟩ := (((vol.upper p.le).eventually_ne (b₂ := ∞) (by finiteness)).and self_mem_nhdsWithin).exists
    exact (mul_le_mul_left (vol.lower p) _).trans (key (fun i => ⟨Divisors.smul_mem (by positivity) (convex _),
      by simpa using convex.reach i (c.idx i) (t := t) (by positivity) le_rfl⟩) (ne_top_of_le_ne_top fin (ultralimit_mono₂ fun i => Rk.mono_left
      (span_mono (Set.image2_subset_right (IsCleared.sections_le_of_le (le_add_of_nonneg_right (smul_nonneg (le_of_lt z) (Z.nonneg _))))))))).ge
  refine (ENNReal.Tendsto.mul_const (vol.upper p) (.inr h.finite)).congr' ?_
  filter_upwards [(vol.upper p).eventually_ne (b₂ := ∞) (by finiteness), self_mem_nhdsWithin] with ε fin z
  exact (key (fun _ => ⟨Divisors.add_mem (Divisors.smul_mem (by positivity) (convex _)) (Divisors.smul_mem (le_of_lt z) (Z.convex _)),
    convex.reach _ _ (by positivity) (le_of_lt z)⟩) fin).symm

theorem IsSteady.spans [NeZero e] (pos : 0 ≤ Q) (runs : c.Runs (T.𝒰.map Prod.fst)) :
    (pairs Z c O τ).Spans (e := e) Z Q c T (onFrames base) m U (lattice O τ V U) := by
  obtain ⟨L, size⟩ := (h.volumes nested convex vol).lattices (act := fun q => ((pairs Z c O τ).x q).comp od) (ENNReal.mul_ne_top (by simp) h.finite) pos ⟨runs.1, runs.2⟩
    fun {_ _ s q} m => (τ q).maps (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m))) ((lies_move _ (lies_move _ (Grand.Variety.lies_range_odd_oddEmbedding s))).mono
      (((Set.disjoint_image_iff (S q.1).J.injective).2 ((Set.disjoint_image_iff even.injective).2
        (Grand.Variety.disjoint_halves.mono_left (Set.image_subset_range ..)))).subset_compl_left))
  refine ⟨L, fun ε p => (Filter.eventually_map.1 (runs.width_le (Z := Z) p)).mono fun q l u m => ?_, fun k => nested _ (.of_forall k), 
    fun i φ m => h.stable i φ m.1 (m.2.mono (Disjoint.subset_compl_left (by
      simpa only [Set.disjoint_image_iff (Function.Embedding.injective _)] using Grand.Variety.disjoint_halves.mono_left (Set.image_subset_range _ V)))), fun t => (size t).trans_le ?_⟩
  · replace m : u ∈ AddSubgroup.closure _ := m.1
    induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨s, i, u, j, a, off, rfl⟩ := m
      exact fun ξ m => subset_span ⟨_, move_mem_sections_of_mem _ (move_mem_sections_of_mem _ (IsCleared.sections_le_of_le l i)), (lies_move _ (Grand.Variety.lies_range_odd_oddEmbedding s)).mono
        ((Set.disjoint_image_iff (S q.1).J.injective).2 (Grand.Variety.disjoint_halves.mono_left (Set.image_subset_range ..))).subset_compl_left, u, j, _, h.full q off ξ m, ((τ q).mul_y ..).symm⟩
    | zero => simp
    | add _ _ _ _ a b => exact fun ξ m => by simpa using add_mem (a ξ m) (b ξ m)
    | neg _ _ a => simpa using a
  rw [mul_right_comm, ENNReal.ofReal_mul' (by positivity)]

end FormsAsCovers.Summit.Robustness.Bridge
