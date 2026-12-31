import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.ApproximateEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.BoundTransfer

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable {H ℒ 𝔎 ι κ : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [IsDirectedOrder ℒ] {𝓒 : Cells n 𝔎 ℒ} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "Θ'" => HodgeSquare.theta M γ

theorem AreFixed.option {ι κ : Type} {δ D} {q : ι → κ → M.X.Lim} (h : AreFixed Q γ δ D q) (p : 0 ≤ δ) (a : ℚ) :
    AreFixed Q γ δ (·.elim a D) fun r : Option ι => r.elim (fun _ => Θ' a) q
  | some r => h r
  | none => ⟨0, le_rfl, by simpa, 1, by simpa using const_mem (one_mem _), isUnit_one, fun _ => ⟨1, ⟨1, map_one _⟩, by simpa⟩⟩

theorem Stage.prods_le {Λ W : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] {ν τ} (s : Stage Q mem ν τ) (const : consts M.X.Lim →+* Module.End Λ W) {K e ϑ θ N x f} (a : IsScalar ϑ)
    (b : IsScalar θ) (mϑ : s.Has K ϑ) (mθ : s.Has (K + e) (θ * N)) (mN : s.Has e N) (mx : x ∈ s.𝓢.all) (mf : f ∈ s.𝓢.sec ((K, K) - x.1)) (eq : x.2 * f = (𝕊).fst ϑ * (𝕊).snd θ) :
    prods const (s.flat true) {unsharedSection Q mem false (K, ϑ)} (prods const (s.flat true) {unsharedSection Q mem true (K + e, θ * N)} ⊤) ≤ prods const (s.flat true) {x} ⊤ := by
  rw [prods_prods (s.isRep true) (Set.singleton_subset_iff.2 (mϑ.unsharedSection _)) (Set.singleton_subset_iff.2 (mθ.unsharedSection _)), Set.image2_singleton, unsharedSection_scalar _ _ a]
  refine prods_dvd (s.isRep true) mx (s := f * (unsharedSection Q mem true (e, N)).2) ?_ ?_
  · convert s.𝓢.mul_mem mf (mN.unsharedSection true) using 2; simp [unsharedSection, sub_add_eq_add_sub]
  have key {R R₂ : Type} [OpField R] [OpField R₂] (x : R →ₒ R₂) {θ} (b : IsScalar θ) (N) : x θ * moveHom relationSites (x (od N)) = moveHom relationSites (x (od (θ * N))) := by
    simp only [map_mul, b.odd_eq_self, (b.map x).moveHom_eq]
  rw [← mul_assoc, eq, mul_assoc]; exact congrArg _ (key (R := M.X.Lim) (𝕊).snd b N)

namespace LayerParameters
variable (P : LayerParameters Q mem H 𝓒) (β : Set (GL (Fin n) 𝔸)) (𝓓 : Finset ℚ)

structure Bounds {Λ W : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (const : consts M.X.Lim →+* Module.End Λ W) (s : Stage Q mem (fun _ => P.ν) fun _ => P.τ)
    (D : ι → ℚ) (q : ι → κ → M.X.Lim) (U : ι → Submodule Λ (κ → W)) (K : ℚ) (x : (ℚ × ℚ) × (𝕊).R) (Z : ℚ × ℚ → Submodule Λ W) (N : ℕ) (ε ε₀ e : ℝ≥0∞) : Prop where
  filtered {Z' : ℚ → Submodule Λ W} : (∀ t ∈ 𝓓, G (Z (t, 5 * P.b)) (Z' t) ≤ ε₀) → Filtered G const (s.π false) s.𝓡 𝓓 (2 * P.b) (fun A C =>
    ∃ (g : 𝔾) (θ : (consts M.X.Lim)ˣ) (e : ι → ℚ) (N : ι → M.X.Lim), g.1 ∈ β ∧ (∀ r, IsSlim 𝕐 P.b P.top ε (e r) ∧ N r ∈ s.𝓡.sec (e r) ∧ IsUnit (N r)) ∧
      A = prods const (evens (s.π false)) {(K, shift M g (Θ' K))} ⊤ ∧ C = rel const (s.π false) (fun r => D r + e r) (fun r i => od θ.1.1 * shift M g (q r i) * od (N r)) U)
    Z' N (P.R P.r₂) e
  mixed {t Z'} : t ∈ 𝓓 → G (Z (t, 5 * P.b) ⊔ prods const (s.flat false) {x} ⊤ (t, 5 * P.b)) Z' ≤ ε₀ → N * G ⊤ Z' ≤ e

variable {β 𝓓} (ι κ) in
theorem exists_bounds [Countable 𝔾] (near : P.IsNear β) (ne : 𝓓.Nonempty) (inside : ∀ t ∈ 𝓓, Set.Icc (t - P.b) t ⊆ P.𝓔 ∧ t ≤ P.top) (m : ℝ≥0) {ε : ℝ≥0∞} (pε : 0 < ε) : ∃ δ > 0,
    ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim}, (∀ r, D r ∈ Set.Icc 0 P.b) → (∀ r i, q r i ∈ Blur.sec M.X.Lim (D r)) → AreFixed Q γ δ D q → ∀ {a K : ℚ}, 0 ≤ a → K ∈ Set.Icc 0 P.b →
    ∀ x ∈ (𝕊).graded.all, IsScalar x.2 → (∀ g : 𝔾, g.1 ∈ β → ∃ f ∈ (𝕊).graded.sec ((K, K) - x.1), x.2 * f = (𝕊).fst (shift M g (Θ' K)) * (𝕊).snd (Θ' K)) →
    ∀ {Λ W : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (const : consts M.X.Lim →+* Module.End Λ W) {U : ι → Submodule Λ (κ → W)}, (∀ r, IsConstantStable const (U r)) →
    .ofReal (P.ν / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m → (∀ r, .ofReal (P.ν / M.X.tower.v) * G (U r) ⊥ ≤ m) → ∀ᶠ p in P.places, ∃ ε₀ > 0, ∀ᶠ s in P.stages,
      let Z₁ := colon const (evens (s.π true)) (a, Θ' a) (rel const (s.π true) D q U)
      P.Bounds β 𝓓 G const s D q U K x (s.null const false a (Θ' a) D q U ⊔ s.times const false p.rels ⊤) (𝓒.index p.l) ε ε₀
        (2 * (P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b + P.R P.r₃ * (tensorSubquotient const (s.π true) ⊤ (Z₁ ⊔ spread const (s.π true) {(K, Θ' K)})).len G (3 * P.b)) + ε) := by
  classical
  have pb := P.counts.pos
  obtain ⟨ζ, pζ, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (Fintype.card ι + 2) * m * (1 + P.R P.r₃) + m * (1 + P.R P.r₂) + 2 * m * (6 * .ofReal (P.ν / M.X.tower.v) + 1) + 1) (by finiteness) pε.ne'
  have pζ' := ENNReal.coe_pos.2 pζ
  have mt (t) (i : t ∈ 𝓓) : t ∈ P.𝓔 ∧ t ≤ P.top := (inside t i).imp_left fun h => h ⟨by linarith, le_rfl⟩
  obtain ⟨α, _, δ, pδ, layers⟩ := P.exists_layers (Option ι) κ (𝓣 := insert (3 * P.b) (𝓓.image (· - 2 * P.b))) near mt ((Finset.forall_mem_insert ..).2 ⟨by linarith,
    Finset.forall_mem_image.2 fun t i => by obtain ⟨_, -, _, -, h, -⟩ := P.counts.main; linarith [(h t (mt t i).1).1]⟩) pζ
  refine ⟨δ, pδ, fun {D q} mD mq fixed a K pa mK x mx cx dvd Λ W _ _ _ G const U shut size lU => ?_⟩
  have mD' : ∀ r : Option ι, r.elim K D ∈ Set.Icc 0 P.b := Option.rec mK mD
  have mq' : ∀ (r : Option ι) i, r.elim (fun _ => Θ' K) q i ∈ Blur.sec M.X.Lim (r.elim K D : ℚ) := Option.rec (fun _ => theta_mem mem (Rat.cast_nonneg.2 mK.1)) mq
  obtain ⟨e, Y, X, slim, layers⟩ := layers mD' mq' (fixed.option pδ.le K)
  have pD (r) := And.intro (mD' r).1 (slim r).low.1
  obtain ⟨η, pη, fine⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card X.J * m + (2 * Fintype.card X.J + 1) * (1 + Fintype.card X.J * m)) (by finiteness) pζ'.ne'
  obtain ⟨cost, sum, serves⟩ := X.exists_serves (Λ := Λ) (𝓣 := 𝓓 ∪ 𝓓.image (· - K)) le_rfl (Finset.forall_mem_union.2 ⟨(mt · · |>.1),
    Finset.forall_mem_image.2 fun t i => (inside t i).1 ⟨by linarith [mK.2], by linarith [mK.1]⟩⟩) ne.inl (ENNReal.coe_pos.2 pη)
  choose f mf dvd using fun g : {g : 𝔾 // g.1 ∈ β} => dvd g g.2
  have c := scalar_theta (M := M) (γ := γ) K
  have mΘ := theta_mem (M := M) mem (Rat.cast_nonneg.2 mK.1)
  filter_upwards [layers, serves, eventually_all.2 fun t : 𝓓 => X.rows const size Y mq' pD (mt t t.2).2 pζ' (Finset.mem_insert_self ..) some shut lU, eventually_all.2 fun t : 𝓓 =>
    X.edge const size Y mq' pD (mt t t.2).2 pζ' (mt t t.2).1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)) none (Classical.arbitrary κ) c] with p ⟨Z, mZ, thin⟩ serves rows edge
  refine ⟨min (η : ℝ≥0∞) ζ / 𝓒.index p.l, ENNReal.div_pos (lt_min (ENNReal.coe_pos.2 pη) pζ').ne' (by simp), ?_⟩
  filter_upwards [serves, eventually_all.2 fun t => rows t Z (thin t t.2), eventually_all.2 fun t => edge t Z (thin t t.2),
    eventually_all.2 fun r => eventually_all.2 fun i => Stage.eventually_has (mq r i), Stage.eventually_has (theta_mem (M := M) mem (Rat.cast_nonneg.2 pa)),
    eventually_all.2 fun j => Stage.eventually_has (shift_mem (Z j).g mΘ), stages_mem₁ mΘ, Stage.eventually_has (Y.mem none),
    Stage.eventually_has ((sections M.X.Lim).mul_mem mΘ (Y.mem none)), stages_mem mx, eventually_all.2 fun j => stages_mem (mf ⟨_, mZ j⟩),
    eventually_all.2 fun j => eventually_all.2 fun r => (stages_mem₁ ((Z j).mem (some r))).and (eventually_all.2 fun i => Stage.eventually_has ((Z j).row_mem mq' (some r) i))]
    with s serves rows edge has ma mϑ mΘ mN mΘN mx mf mrow Z₁
  have st : (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z₁ :=
    stable_colon (s.model true) s.full ma.1 (scalar_theta _).commute fun _ _ _ m => (over_rel (s.model true) s.full shut (has · · |>.1)).bot m
  have relates := s.relates shut has ma (scalar_theta _) p.rels
  have narrow := (len_narrow (const := const) (Z := Z₁) (s.model true) s.full size mΘ mN.1 (3 * P.b)).trans
    (add_le_add le_rfl (mul_le_mul_right ((slim none).onto _ ⟨by linarith [mK.2], by linarith [mK.1, P.range.1]⟩ _ (Y.mem none) (Y.unit none)) _))
  replace edge (t) := (edge t Z₁ st).mono (fun _ => le_rfl) (add_le_add_left (add_le_add_left (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right narrow _)) _) _) _)
  have scale {x : ℝ≥0∞} (l : x ≤ min (η : ℝ≥0∞) ζ / 𝓒.index p.l) := le_min_iff.1 ((mul_le_mul_right l (𝓒.index p.l)).trans ENNReal.mul_div_le)
  refine ⟨fun {Z'} close => .mono subset_rfl (fun _ _ => id) ?_ (relates.filtered X (q := fun j r => (Z j).row _ (some r)) shut size sum serves mϑ (fun _ => c.map _) (mrow · · |>.2)
    (fun j => ⟨(Z j).g, (Z j).θ, (e <| some ·), ((Z j).N <| some ·), mZ j, fun r => ⟨⟨(slim _).low, fun t i N a b => ((slim _).onto t i N a b).trans
      ((le_mul_of_one_le_right' le_add_self).trans tiny.le)⟩, (mrow j r).1, (Z j).unit _⟩, rfl, rfl⟩)
    (fun t i => ⟨Finset.mem_union_left _ i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)⟩) (fun t i => (scale (close t i)).1) fun t i =>
      (rows ⟨t, i⟩ Z₁ st fun t ξ x => (over_rel (s.model true) s.full shut (has · · |>.1)).bot (by rw [add_sub_cancel_left]; exact ma.1) ξ x).add
        ((edge ⟨t, i⟩).mono (fun _ => cokernel_anti (prods_mono subset_rfl le_top)) le_rfl)), fun {t Z'} i close => ?_⟩
  · grw [mul_comm _ (η : ℝ≥0∞), fine, ← tiny]; exact le_of_eq (by ring)
  refine (mul_le_mul_right (G.triangle ..) _).trans ((mul_add ..).trans_le ((add_le_add (relates.mixed X mx cx ((edge ⟨t, i⟩).mono
    (fun ω => cokernel_anti (s.prods_le const (c.map _) c (mϑ ω.2) mΘN mN mx (mf ω.2) (dvd _))) le_rfl)) (scale close).2).trans ?_))
  grw [← tiny]
  exact le_iff_exists_add.2 ⟨Fintype.card ι * (m * ζ + P.R P.r₃ * (m * ζ)) + (m * (6 * .ofReal (P.ν / M.X.tower.v) * ζ + ζ) + P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b), by ring⟩

end LayerParameters
end FormsAsCovers.Blur.ModuleRanks.Layer
