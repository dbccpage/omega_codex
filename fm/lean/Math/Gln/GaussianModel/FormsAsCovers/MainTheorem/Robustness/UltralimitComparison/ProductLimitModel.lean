import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LatticeVolumesFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FiniteLevelModule

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Model.Over MulOpposite Submodule
open Filter (Tendsto)
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (Rk Gauge consts)
open scoped ENNReal
variable {P I K Ω : Type} [Divisors P] {d e k J : ℕ} {X : Summit.Model P d} {distant : Bool} (Z : Widths X distant) (Q : ℕ → P → ℝ) (c : LevelIndexing I) [OpField K] [Consts K X.self.Fn]
  (B : I → Bimodule K X.self.Fn) (S V A : I × ℕ → Type) [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (S q) (A q)]
local notation "𝔽" => X.self.Fn

abbrev LevelIndexing.fst : LevelIndexing (I × ℕ) := ⟨(c.term ·.1), (c.idx ·.1)⟩

structure Pairs where
  y (q) : (B q.1).Φ →+* Module.End (S q) (V q)
  x (q) : 𝔽 →+* Module.End (S q) (A q)
  mul (q) : (B q.1).U →+ V q →ₗ[S q] A q
  x_mul (q a u ξ) : mul q ((B q.1).x (ev a) u) ξ = x q a (mul q u ξ)
  mul_y (q a u ξ) : mul q (op a • u) ξ = mul q u (y q a ξ)

variable {B S V A}

def Bimodule.tamed (B : Bimodule K 𝔽) (C : Set B.Φ) (N : Set 𝔽) : AddSubgroup B.U := .closure {v | ∃ a ∈ N, ∃ u ∈ B.L, ∃ φ ∈ C, op φ • B.x (ev (od (ev a))) u = v}

theorem Bimodule.exists_tamed {B : Bimodule K 𝔽} {C N u} (dense : ∀ a, B.j (ev (od a)) ∈ closure C) (m : u ∈ B.made N) :
    ∀ ε > 0, ∃ v ∈ B.tamed C N, Rk (B.Φᵐᵒᵖ ∙ (u - v)) ⊥ ≤ .ofReal ε := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    intro ε p
    obtain ⟨a, x, u, y, s, rfl⟩ := m
    obtain ⟨φ, m, l⟩ := Metric.mem_closure_iff.1 (dense s) ε p
    exact ⟨_, AddSubgroup.subset_closure ⟨a, x, u, y, φ, m, rfl⟩,
      (Rk_le_source (φ := B.j (ev (od s)) - φ) (by rw [op_sub, sub_smul]; exact sub_self _)).trans (by grw [← dist_eq_norm, l])⟩
  | zero => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    intro ε p
    obtain ⟨⟨u, i, a⟩, v, j, b⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
    refine ⟨_, add_mem i j, (Rk.mono_left ((span_singleton_le_iff_mem ..).2 ?_)).trans ((Rk.sup_le_add ..).trans ((add_le_add a b).trans ?_))⟩
    · rw [add_sub_add_comm]; exact add_mem_sup (mem_span_singleton_self _) (mem_span_singleton_self _)
    · rw [← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]
  | neg _ _ a => exact fun ε p => let ⟨v, m, l⟩ := a ε p; ⟨_, neg_mem m, by rwa [← neg_sub', ← Set.neg_singleton, span_neg]⟩

namespace Pairs
variable (p : Pairs B S V A) (T : Limit S) (tame : ∀ i, Set (B i).Φ) (m : ℝ)

variable (Ω) in
def pi : Pairs B S (Ω → V ·) (Ω → A ·) := ⟨fun q => onColumns Ω (p.y q), fun q => onColumns Ω (p.x q), fun q => .mk' (p.mul q · |>.compLeft Ω) fun _ _ => by rw [map_add]; rfl,
  fun _ _ _ _ => funext fun _ => p.x_mul .., fun _ _ _ _ => funext fun _ => p.mul_y ..⟩

structure Spans (U : ∀ q, Submodule (S q) (V q)) (Γ : (P → ℝ) → ∀ q, Submodule (S q) (A q)) : Prop where
  lattices : Z.Lattices Q c.fst T.𝒰 T.ℓ (fun q => (p.x q).comp od) Γ
  narrow : ∀ ε > (0 : ℝ), ∀ᶠ q : I × ℕ in T.𝒰, ∀ u ∈ (B q.1).L, ∀ ξ ∈ U q, p.mul q u ξ ∈ Γ (ε • Z.W (c.idx q.1)) q
  inner {s : I × ℕ → Prop} : (∀ i, ∀ᶠ n in late, s (i, n)) → ∀ᶠ q in T.𝒰, s q
  stable (i) : ∀ φ ∈ tame i, ulim late (fun n => T.ℓ (i, n) ((U _).map (p.y (i, n) φ)) (U _)) = 0
  size (t) : T.len (c.fst.row Q Γ t) (fun _ => ⊥) ≤ .ofReal (m * max (t : ℝ) 0 ^ e) * T.len U fun _ => ⊥

variable {Z Q c p T tame m}

theorem Spans.near {U Γ t} (h : p.Spans (e := e) Z Q c T tame m U Γ) {N : ℕ → Set 𝔽} (exact : ∀ ε > 0, ∀ᶠ i in late, Z.Exact Q ε t (N i)) {u : ∀ i, (B i).U}
    (mem : ∀ i, u i ∈ (B i).tamed (tame i) (N (c.term i))) : T.len (fun q => (U q).map (p.mul q (u q.1))) (c.fst.row Q Γ t) = 0 := by
  let Y (q : I × ℕ) := ⨆ a ∈ N (c.term q.1), ⨆ v ∈ (B q.1).L, ((U q).map (p.mul q v)).map (p.x q (od (ev a)))
  have L := h.lattices.move TestsBoundedBy.even
  refine null_le (ultralimit_eq_zero_iff.2 fun δ z => h.inner fun i => ultralimit_eq_zero_iff.1 ?_ δ z) (L.null (Y := Y) fun ε z => ?_) fun q => (T.ℓ q).triangle _ (Y q) _
  · change ulim late (fun n => T.ℓ (i, n) ((U _).map (p.mul (i, n) (u i))) (Y _)) = 0
    specialize mem i; generalize u i = v at mem
    induction mem using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨a, x, v, y, s, k, rfl⟩ := m
      refine bot_unique ((ultralimit_mono₂ fun n => le_trans (Gauge.mono _ ?_ (le_iSup₂_of_le a x (le_biSup (fun v => ((U (i, n)).map (p.mul (i, n) v)).map (p.x (i, n) (od (ev a)))) y)))
        ((Gauge.map_le _ (p.x (i, n) (od (ev a))) ..).trans (Gauge.map_le _ (p.mul (i, n) v) ..))).trans (h.stable i s k).le)
      rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, ⟨_, ⟨ξ, m, rfl⟩, rfl⟩, ((p.mul_y (i, n) ..).trans (p.x_mul ..)).symm⟩
    | zero => simp
    | add _ _ _ _ a b => exact null_le a b fun n => by rw [map_add]; exact (Gauge.mono_left _ (map_add_le ..)).trans (Gauge.sup_le_add ..)
    | neg _ _ a => simpa using a
  filter_upwards [L.runs.eventually (exact _ (half_pos z)), h.narrow _ (half_pos z)] with q ⟨τ, m, unit, k⟩ narrow
  refine ⟨τ, IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_right (half_le_self z.le) (Z.nonneg _)) m, unit, show _ ≤ comap _ _ from iSup₂_le fun a i => iSup₂_le fun v j => ?_⟩
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  have := L.maps (k a i) _ (narrow v j ξ m)
  rwa [add_assoc, ← add_smul, add_halves, map_mul] at this
end Pairs

theorem same_of_le {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] {G : Gauge Λ} {A B : Submodule Λ M} (le : G A B = 0) (fin : G A ⊥ ≠ ∞) (l : G B ⊥ ≤ G A ⊥) : Same G A B :=
  ⟨le, bot_unique ((ENNReal.add_le_add_iff_right fin).1 ((G.swap bot_le bot_le).trans_le (add_le_add le.le l)))⟩

theorem len_corner {Λ M M' C : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [OpField C] (G : Gauge Λ) (κ : C →+* Module.End Λ M)
    (ψ : Fin J → M →ₗ[Λ] M') {a : C} (fix : ∀ l ξ, ψ l (κ a ξ) = ψ l ξ) {U : Submodule Λ M} (full : ∀ c, ∀ ξ ∈ U, κ c ξ ∈ U) (fin : G U ⊥ ≠ ∞) :
    G (⨆ l, U.map (ψ l)) ⊥ + G ((pi .univ fun _ => U.map (κ a)) ⊓ (LinearMap.lsum Λ (fun _ => M) ℕ ψ).ker) ⊥ = J * (.ofReal ‖a‖ * G U ⊥) := by
  convert G.map_add_ker (LinearMap.lsum Λ (fun _ => M) ℕ ψ) (pi .univ fun _ => U.map (κ a)) using 3
  · simp only [← iSup_map_single, Submodule.map_iSup, ← map_comp]; congr! 3
    exact LinearMap.ext fun ξ => ((LinearMap.lsum_piSingle ..).trans (fix _ ξ)).symm
  · rw [← pi_univ_bot (ι := Fin J), G.pi, gauge_corner κ full (by simp) fin]; simp

theorem same_corner {Λ M M' C : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [OpField C] {G : Gauge Λ} (κ : C →+* Module.End Λ M)
    {ψ : Fin J → M →ₗ[Λ] M'} {a : C} (fix : ∀ l ξ, ψ l (κ a ξ) = ψ l ξ) {U : Submodule Λ M} (full : ∀ c, ∀ ξ ∈ U, κ c ξ ∈ U) (fin : G U ⊥ ≠ ∞)
    (inj : ∀ ξ : Fin J → M, ∑ l, ψ l (ξ l) = 0 → ∀ l, κ a (ξ l) = 0) (idem : a * a = a) {L} (near : G (⨆ l, U.map (ψ l)) L = 0) (size : G L ⊥ ≤ J * (.ofReal ‖a‖ * G U ⊥)) :
    Same G (⨆ l, U.map (ψ l)) L := by
  have := len_corner G κ ψ fix full fin
  rw [G.eq_zero (X := _ ⊓ _) (Y := (⊥ : Submodule Λ (Fin J → M))), add_zero] at this
  · exact same_of_le near (this ▸ by finiteness) (this ▸ size)
  rintro ξ ⟨m, k⟩; funext l
  obtain ⟨x, -, e⟩ := m l trivial
  exact .trans (by rw [← e, ← Module.End.mul_apply, ← map_mul, idem]) (inj ξ (by simpa using k) l)

variable {Z Q c} {Y : Polarised K Unit e} [NeZero e] {m : ℝ}

theorem Body.isTie_of_length_le {Λ : Type} [Ring Λ] {G : Gauge Λ} (C : Body Λ k Y) {M : Presentation Y.Lim Λ k} {N : Submodule Λ M.W} {μ : ScaledLengthModel Y} {φ : ℚ → Fin J → M.W →ₗ[Λ] C.V}
    (eq : J * μ.ν = m) (closed : G.Closed (⊥ : Submodule Λ M.W)) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (full : ∀ a, ∀ ξ ∈ N, M.const a ξ ∈ N)
    (comm : ∀ {a b z}, z ∈ μ.𝓡.sec (b - a) → a ≤ μ.τ → b ≤ μ.τ → ∀ l ξ, C.act z (φ a l ξ) = φ b l (M.const (μ.π a b z) ξ))
    (big : ∀ t > 0, t ≤ μ.τ → .ofReal (m * t ^ e) * G (⊤ : Submodule Λ M.W) ⊥ ≤ G (⨆ l, map (φ t l) ⊤) ⊥)
    (lat : ∀ r : Option (Fin k), ∀ t ≤ μ.τ, G (⨆ l, (r.elim ⊤ (coeffs M)).map ((φ t l).compLeft _)) (C.lat r t) = 0 ∧
      G (C.lat r t) ⊥ ≤ .ofReal (m * max (t : ℝ) 0 ^ e) * G (r.elim ⊤ (coeffs M)) ⊥)
    (nil : ∀ t ≤ μ.τ, G (⨆ l, N.map (φ t l)) (C.nil t) = 0 ∧ G (C.nil t) ⊥ ≤ .ofReal (m * max (t : ℝ) 0 ^ e) * G N ⊥) : C.IsDirectSumOfModel G M N μ φ := by
  have unit {t} (le : t ≤ μ.τ) : ∃ a, Layer.moveConsts TestsBoundedBy.odd a = μ.π t t 1 ∧ a * a = a ∧ ∀ x, J * (.ofReal ‖a‖ * x) = ENNReal.ofReal (m * max (t : ℝ) 0 ^ e) * x := by
    obtain ⟨a, mem, k⟩ := μ.is.one_eq t
    have e : Layer.moveConsts TestsBoundedBy.odd ⟨a, mem⟩ = μ.π t t 1 := Subtype.ext k.symm
    refine ⟨_, e, Subtype.ext (QuaternionForms.move_injective TestsBoundedBy.odd (show od _ = od _ by
      rw [Subring.coe_mul, map_mul, ← k, ← Subring.coe_mul, ← μ.is.isRep.mul (μ.𝓡.one_mem' t) (μ.𝓡.one_mem' t), one_mul])), fun x => ?_⟩
    rw [← eq, mul_assoc (J : ℝ), ← μ.is.rank le, k, Grand.Variety.norm_hom, ENNReal.ofReal_mul J.cast_nonneg, ENNReal.ofReal_natCast, mul_assoc]; rfl
  have fix {t} (le : t ≤ μ.τ) (l ξ) : φ t l (M.const (μ.π t t 1) ξ) = φ t l ξ := by rw [← comm (μ.𝓡.one_mem' t) le le, map_one]; rfl
  let κ : QuaternionForms.Const Y.Lim →+* _ := M.const.comp (Layer.moveConsts TestsBoundedBy.odd)
  have val {a t} (e : Layer.moveConsts TestsBoundedBy.odd a = μ.π t t 1) : κ a = M.const (μ.π t t 1) := congrArg M.const e
  have ker {t} (le : t ≤ μ.τ) (ξ : Fin J → M.W) (z : ∑ l, φ t l (ξ l) = 0) (l) : M.const (μ.π t t 1) (ξ l) = 0 := by
    obtain ⟨a, ea, -, size⟩ := unit le
    have key := (len_corner G κ (φ t) (a := a) (val ea ▸ fix le) (fun _ _ _ => mem_top) fin).trans (size _)
    replace big : ENNReal.ofReal (m * max (t : ℝ) 0 ^ e) * G (⊤ : Submodule Λ M.W) ⊥ ≤ G (⨆ l, map (φ t l) ⊤) ⊥ := by
      obtain z | z := le_or_gt t 0; · simp [z, NeZero.ne e]
      rw [max_eq_left (by positivity)]; exact big t z le
    replace key := bot_unique ((ENNReal.add_le_add_iff_left (by finiteness)).1 ((add_le_add big le_rfl).trans (key.trans (add_zero _).symm).le))
    rw [val ea] at key
    have := (G.map_le (LinearMap.proj l) ..).trans key.le
    rw [Submodule.map_bot] at this
    exact closed (bot_unique this) ⟨fun l => M.const (μ.π t t 1) (ξ l), ⟨fun l _ => ⟨ξ l, trivial, rfl⟩, by simpa [fix le] using z⟩, rfl⟩
  refine ⟨comm, fun r t le => ?_, fun {t} le => ?_, (ker · _)⟩ <;> obtain ⟨a, ea, idem, size⟩ := unit le
  · exact same_corner (onColumns (Fin k) κ) (a := a) (fun l ξ => funext fun i => (val ea ▸ fix le l (ξ i) : φ t l (κ a _) = _))
      (fun c => isShut_const_elim M r (c := Layer.moveConsts TestsBoundedBy.odd c) (Layer.lies_odd _)) (gauge_ne_top fin _ _)
      (fun ξ z l => funext fun i => (val ea ▸ ker le (ξ · i) (by simpa using congrFun z i) l : κ a _ = 0)) idem (lat r t le).1 ((lat r t le).2.trans (size _).ge)
  exact same_corner κ (a := a) (val ea ▸ fix le) (fun _ => full _) (G.ne_top_of_le fin le_top le_rfl) (val ea ▸ ker le) idem (nil t le).1 ((nil t le).2.trans (size _).ge)

variable {T : Limit S} {M : Type} [AddCommGroup M] [Module (∀ q, S q) M] {ι : M →ₗ[∀ q, S q] T.Space V}

namespace Action
variable {F : Type} [OpField F] (α : Action F A T) (g : Fin J → ∀ q, V q →ₗ[S q] A q)

theorem same_image {U : Submodule _ M} {N} (s : Same T.G (U.map ι) (T.lim N)) :
    Same T.G (⨆ l, U.map (α.far ∘ₗ T.map (g l) ∘ₗ ι)) (α.sub fun q => ⨆ l, (N q).map (g l q)) := by
  have := T.lim_biSup Set.finite_univ fun l q => (N q).map (g l q)
  simp only [iSup_univ, T.lim_map] at this
  refine .trans ?_ (α.same_sub _)
  rw [this, Submodule.map_iSup]
  exact .iSup fun l => by rw [map_comp, map_comp]; exact (s.map (T.map (g l))).map α.far

theorem map_limitSubmodule_null_of_length_eq_zero {U : Submodule _ (Ω → M)} {N Γ} (s : Same T.G (U.map (ι.compLeft Ω)) ((T.lim N).map T.cols)) (l)
    (h : T.len (fun q => (N q).map ((g l q).compLeft Ω)) Γ = 0) : T.G (U.map ((α.far ∘ₗ T.map (g l) ∘ₗ ι).compLeft Ω)) (α.subs Γ) = 0 := by
  rw [← T.len_lim] at h
  have a := (s.map ((α.far ∘ₗ T.map (g l)).compLeft Ω)).1
  rw [← map_comp] at a
  refine T.G.zero_trans a (bot_unique (le_trans (T.G.mono_left ?_) (((T.G.map_le (α.far.compLeft Ω) _ _).trans (T.G.map_le T.cols _ _)).trans h.le)))
  rintro _ ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨_, fun q => ⟨x q, m q, rfl⟩, rfl⟩, rfl⟩, rfl⟩
end Action

variable {f : Y.F →ₒ X.self.Fn} {p : Pairs B S V A}

theorem AreFrames.exists_tame {𝒰 N τ ω F u} (h : AreFrames (J := J) 𝒰 c.term B e m N τ ω F u) (runs : c.Runs 𝒰) {tame : ∀ i, Set (B i).Φ}
    (dense : ∀ i a, (B i).j (ev (od a)) ∈ closure (tame i)) : ∃ v : ℚ → ∀ i, Fin J → (B i).U, (∀ t ≤ τ, ∀ i l, v t i l ∈ (B i).tamed (tame i) (N t (c.term i))) ∧
      (∀ t > 0, t ≤ τ → ∀ ⦃Z⦄, Faint 𝒰 B Z → .ofReal (m * t ^ e) ≤ ulim 𝒰 fun i => Rk (span (B i).Φᵐᵒᵖ (.range (v t i))) (Z i)) ∧
      ∀ {a b} {z : ℕ → 𝔽} {ζ : ℕ → K} {φ : ∀ i, (B i).Φ}, a ≤ τ → b ≤ τ → Models.Null (emb K 𝔽) ω (fun i => ev (z i) * od (F a i) - od (F b i) * emb K 𝔽 (ζ i)) →
        Tendsto (fun i => ‖φ i - (B i).j (ev (ζ (c.term i)))‖) 𝒰 (𝓝 0) → ∀ l, Faint 𝒰 B fun i => _ ∙ ((B i).x (ev (ev (z (c.term i)))) (v a i l) - op (φ i) • v b i l) := by
  choose! v mem near using fun t (le : t ≤ τ) i l => (B i).exists_tamed (dense i) (h.mem i l le) _ (Nat.one_div_pos_of_nat (n := c.term i))
  replace near {t} (le : t ≤ τ) (l) := Faint.of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat.comp (runs.term.mono_right Nat.hyperfilter_le_atTop)) (near t le · l)
  refine ⟨v, mem, fun t p le Z faint => ?_, fun {a b z ζ φ} la lb null small l => ?_⟩
  · have all (s : Finset (Fin J)) : Faint 𝒰 B fun i => s.sup (fun l => _ ∙ (u t i l - v t i l)) ⊔ Z i := by
      induction s using Finset.cons_induction with
      | empty => simpa
      | cons l s _ k => simpa only [Finset.sup_cons, sup_assoc] using (near le l).sup k
    refine (h.long p le (all .univ)).trans (ultralimit_mono₂ fun i => (Rk.mono_left (span_le.2 (Set.range_subset_iff.2 fun l => ?_))).trans
      ((Rk.sup_self ..).trans_le (Rk.anti_right le_sup_right)))
    exact mem_sup.2 ⟨_, subset_span ⟨l, rfl⟩, _, mem_sup_left (Finset.le_sup (f := fun l => (B i).Φᵐᵒᵖ ∙ (u t i l - v t i l)) (Finset.mem_univ l) (mem_span_singleton_self _)),
      add_sub_cancel ..⟩
  refine (((h.carries la lb null l).sup ((near la l).map (ev <| z <| c.term ·))).sup ((near lb l).sup (.of_tendsto small fun i =>
    Rk_le_source (v := u b i l) (sub_self _)))).mono fun i => (span_singleton_le_iff_mem ..).2 (Set.mem_of_eq_of_mem ?_ (add_mem_sup
      (sub_mem_sup (mem_span_singleton_self _) (mem_map_of_mem (mem_span_singleton_self _))) (sub_mem_sup (smul_mem _ (op (φ i)) (mem_span_singleton_self _)) (mem_span_singleton_self _))))
  rw [map_sub, smul_sub, op_sub, sub_smul]; abel

theorem null_of_apart {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] {G : Gauge Λ} {A L R : Submodule Λ M} (near : G A L = 0) (le : A ≤ R) (fin : G L ⊥ ≠ ∞)
    (apart : G L ⊥ ≤ G L R) : G A ⊥ = 0 := by
  have := G.add_of_le (inf_le_left (a := L) (b := R)) bot_le
  rw [G.self_inf] at this
  exact G.zero_trans (Y := L ⊓ R) (by simpa [le, near] using G.inf_inf A R L R)
    (bot_unique ((ENNReal.add_le_add_iff_left fin).1 ((add_le_add apart le_rfl).trans (this.trans (add_zero _).symm).le)))

theorem Limit.comm_of_null {L : ∀ q, Submodule (S q) (A q)} {g : ∀ q, V q →ₗ[S q] A q} {ξ} (mem : T.map g ξ ∈ T.G.closure (T.lim L))
    (fin : T.len L (fun _ => ⊥) ≠ ∞) (apart : T.len L (fun _ => ⊥) ≤ T.len L fun q => (g q).range) : T.map g ξ = 0 := by
  simp only [← T.len_lim, T.lim_bot] at fin apart
  obtain ⟨x, rfl⟩ := T.cls_surjective ξ
  exact T.closed_bot (null_of_apart (T.G.le_closure_iff.1 inf_le_left) inf_le_right fin apart) ⟨mem, _, fun q => ⟨x q, rfl⟩, rfl⟩

theorem ultralimit_mul_ultralimit_le {α : Type} {𝒰 : Ultrafilter α} {f g k : α → ℝ≥0∞} (h : ∀ q, f q * g q ≤ k q) : ulim 𝒰 f * ulim 𝒰 g ≤ ulim 𝒰 k := ENNReal.mul_le_of_forall_lt fun _ a _ b =>
  le_ultralimit ((((tendsto_ultralimit₂ ..).eventually_const_lt a).and ((tendsto_ultralimit₂ ..).eventually_const_lt b)).mono fun q l => (mul_le_mul' l.1.le l.2.le).trans (h q))

theorem ultralimit_map {α β : Type} (𝒰 : Ultrafilter α) (p : α → β) (f : β → ℝ≥0∞) : ulim (𝒰.map p) f = ulim 𝒰 (f <| p ·) := ultralimit_eq_iff_tendsto.2 (tendsto_ultralimit₂ 𝒰 (f <| p ·))

variable (Z Q c B f m) in
structure Widths.Frames (𝒰 : Ultrafilter I) (tame : ∀ i, Set (B i).Φ) (μ : ScaledLengthModel Y) (J : ℕ) where
  v : ℚ → ∀ i, Fin J → (B i).U
  pad : ℚ → ℕ → Set 𝔽
  eq : J * μ.ν = m
  exact (t) : ∀ ε > 0, ∀ᶠ i in late, Z.Exact Q ε t (pad t i)
  made : ∀ t ≤ μ.τ, ∀ i l, v t i l ∈ (B i).tamed (tame i) (pad t (c.term i))
  long : ∀ t > 0, t ≤ μ.τ → ∀ ⦃Z⦄, Faint 𝒰 B Z → .ofReal (m * t ^ e) ≤ ulim 𝒰 fun i => Rk (span (B i).Φᵐᵒᵖ (.range (v t i))) (Z i)
  faint {a b z} {ζ : ℕ → K} {φ : ∀ i, (B i).Φ} : Terms.lim f z ∈ μ.𝓡.sec (b - a) → a ≤ μ.τ → b ≤ μ.τ → UltraPower.mk late ζ = value Y (μ.π a b (Terms.lim f z)) →
    Tendsto (fun i => ‖φ i - (B i).j (ev (ζ (c.term i)))‖) 𝒰 (𝓝 0) →
      ∀ l, Faint 𝒰 B fun i => _ ∙ ((B i).x (ev (ev (Terms.seq f z (c.term i)))) (v a i l) - op (φ i) • v b i l)

theorem Widths.IsRelative.nonempty_frames {𝒰 Γ} (R : Z.IsRelative Q f c 𝒰 B Γ m) (h : Z.Holds f Y.tower Q) {tame : ∀ i, Set (B i).Φ}
    (dense : ∀ i a, (B i).j (ev (od a)) ∈ closure (tame i)) (μ : ScaledLengthModel Y) (eq : J * μ.ν = m) : Nonempty (Z.Frames Q c B m f 𝒰 tame μ J) :=
  let ⟨_, _, _, _, frames, exact, carries⟩ := R.exists_frames h μ.is eq
  let ⟨v, made, long, faint⟩ := frames.exists_tame R.lattices.runs dense
  ⟨v, _, eq, exact, made, long, fun m a b e => faint a b (carries m a b e)⟩

set_option maxHeartbeats 600000 in
theorem Widths.Frames.ultralimit_comparison {tame μ} (F : Z.Frames Q c B m f (T.𝒰.map Prod.fst) tame μ J) (h : Z.Holds f Y.tower Q) (M : Presentation Y.Lim (∀ q, S q) k) (null : Submodule _ M.W)
    (ι : M.W →ₗ[∀ q, S q] T.Space V) (inj : Function.Injective ι)
    (const : ∀ a, ∃ (ζ : ℕ → K) (φ : ∀ i, (B i).Φ), UltraPower.mk late ζ = value Y a ∧ Tendsto (fun i => ‖φ i - (B i).j (ev (ζ (c.term i)))‖) (T.𝒰.map Prod.fst) (𝓝 0) ∧
      ∀ ξ, ι (M.const a ξ) = T.map (fun q => p.y q (φ q.1)) (ι ξ))
    {W ΓW N ΓN} {U ΓU : Option (Fin k) → _} (w : p.Spans (e := e) Z Q c T tame m W ΓW) (n : p.Spans (e := e) Z Q c T tame m N ΓN) (u : ∀ r, (p.pi (Fin k)).Spans (e := e) Z Q c T tame m (U r) (ΓU r))
    (L : Z.Lattices Q c.fst T.𝒰 T.ℓ p.x ΓW) (fin : T.len W (fun _ => ⊥) ≠ ∞) (sameW : Same T.G (map ι ⊤) (T.lim W)) (sameN : Same T.G (null.map ι) (T.lim N)) (full : ∀ a, ∀ ξ ∈ null, M.const a ξ ∈ null)
    (sameU : ∀ r, Same T.G ((r.elim ⊤ (coeffs M)).map (ι.compLeft _)) ((T.lim (U r)).map T.cols))
    (positive : ∀ q (v : Fin J → (B q.1).U) w, Rk (span _ (.range v)) ((B q.1).Φᵐᵒᵖ ∙ w) * T.ℓ q (W q) ⊥ ≤ T.ℓ q (⨆ l, (W q).map (p.mul q (v l))) (p.mul q w).range) :
    Body.IsDirectSumOfModel T.G ⟨_, (L.ambient h).act.comp ev, fun r t => L.action.subs (c.fst.row Q (ΓU r) t), fun t => L.action.sub (c.fst.row Q ΓN t)⟩
      M null μ fun t l => L.action.far ∘ₗ T.map (fun q => p.mul q (F.v t q.1 l)) ∘ₗ ι := by
  obtain ⟨v, _, eq, exact, made, long, faint⟩ := F
  let α := L.action
  let g (t l) (q : I × ℕ) := p.mul q (v t q.1 l)
  have len {U : Submodule _ M.W} {N} (s : Same T.G (U.map ι) (T.lim N)) : T.G U ⊥ = T.len N fun _ => ⊥ := by
    rw [← T.G.map_eq inj, Submodule.map_bot, s.eq (.of_eq (T.lim_bot (V := V)).symm), T.len_lim]
  have near {N Γ t} (k : p.Spans (e := e) Z Q c T tame m N Γ) (le : t ≤ μ.τ) : T.len (fun q => ⨆ l, (N q).map (g t l q)) (c.fst.row Q Γ t) = 0 :=
    bot_unique ((ultralimit_mono₂ fun q => (T.ℓ q).iSup_le_sum _ _).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero fun l _ => k.near (exact t) (made t le · l))).le)
  have big {t} (z : 0 < t) (le : t ≤ μ.τ) {x : ∀ i, (B i).U} (k : Faint (T.𝒰.map Prod.fst) B fun i => _ ∙ x i) :
      .ofReal (m * t ^ e) * T.len W (fun _ => ⊥) ≤ T.len (fun q => ⨆ l, (W q).map (g t l q)) fun q => (p.mul q (x q.1)).range :=
    (mul_le_mul_left ((long t z le k).trans (ultralimit_map ..).le) _).trans (ultralimit_mul_ultralimit_le fun q => positive q (v t q.1) (x q.1))
  have inside {t} (le : t ≤ μ.τ) (l ξ) : T.map (g t l) (ι ξ) ∈ T.G.closure (T.lim (c.fst.row Q ΓW t)) :=
    T.map_mem (w.near (u := (v t · l)) (exact t) (made t le · l)) (T.G.le_closure_iff.2 sameW.1 ⟨ξ, trivial, rfl⟩)
  refine Body.isTie_of_length_le (φ := fun t l => α.far ∘ₗ T.map (g t l) ∘ₗ ι)
    ⟨_, (L.ambient h).act.comp ev, fun r t => α.subs (c.fst.row Q (ΓU r) t), fun t => α.sub (c.fst.row Q ΓN t)⟩ eq (fun U z ξ m => ?_) (len sameW ▸ fin) full (fun {a b z} mem la lb l ξ => ?_) (fun t z le => ?_)
    (fun r t le => ⟨T.G.iSup_eq_zero.2 fun l => α.map_limitSubmodule_null_of_length_eq_zero (g t) (sameU r) l ((u r).near (u := (v t · l)) (exact t) (made t le · l)), ?_⟩) fun t le =>
    ⟨T.G.zero_trans (α.same_image (g t) sameN).1 (bot_unique ((α.len_sub_le _ _).trans (near n le).le)), ?_⟩
  · rw [← T.G.map_eq inj, Submodule.map_bot] at z
    exact (map_eq_zero_iff ι inj).1 (T.closed_bot z ⟨ξ, m, rfl⟩)
  · obtain ⟨z, good, rfl⟩ := h.exists_good (μ.is.le _ mem)
    obtain ⟨ζ, φ, val, small, const⟩ := const (μ.π a b (Terms.lim f z))
    replace faint := faint mem la lb val small l
    have keeps := good.2 (L.move TestsBoundedBy.even) a
    rw [sub_add_cancel] at keeps
    have key : T.map (fun q => p.mul q ((B q.1).x (ev (ev (Terms.seq f z (c.term q.1)))) (v a q.1 l) - op (φ q.1) • v b q.1 l)) (ι ξ) =
        α.ops (ev <| Terms.seq f z ·) (T.map (g a l) (ι ξ)) - T.map (g b l) (ι (M.const (μ.π a b (Terms.lim f z)) ξ)) := by
      obtain ⟨x, e⟩ := T.cls_surjective (ι ξ)
      rw [const, ← e]
      refine .trans (congrArg T.cls (funext fun q => ?_)) (map_sub T.cls (fun q => p.x q _ (g a l q (x q))) fun q => g b l q (p.y q (φ q.1) (x q)))
      exact (DFunLike.congr_fun (map_sub (p.mul q) _ _) (x q)).trans (congrArg₂ (· - ·) (p.x_mul ..) (p.mul_y ..))
    have zero := T.comm_of_null (key ▸ sub_mem (T.map_mem keeps (inside la l ξ)) (inside lb l _)) (L.finite b) <| (w.size b).trans <| by
      obtain z | z := le_or_gt b 0; · simp [z, NeZero.ne e]
      rw [max_eq_left (by positivity)]
      exact (big z lb faint).trans ((ultralimit_mono₂ fun q => (T.ℓ q).triangle ..).trans (ultralimit_add₂.trans ((congrArg (· + _) (near w lb)).trans (zero_add _))).le)
    refine .trans (congrArg (α.hom · _) ((Grand.Variety.map_ev (UltraPower.map late f) _).trans ?_)) ((α.hom_far ..).trans (congrArg α.far (sub_eq_zero.1 (key.symm.trans zero))))
    rw [← Terms.mk_seq]; exact Blur.Steady.move_mk ..
  · rw [len sameW, (α.same_image (g t) sameW).eq α.sub_bot, (L.isEven t).len_sub (near w le) (by simp [Limit.len])]
    exact (big z le (x := 0) (.of_tendsto tendsto_const_nhds (by simp))).trans (ultralimit_mono₂ fun q => (T.ℓ q).anti_right bot_le)
  · have e := (T.G.map_eq T.cols_injective _ _).trans (T.len_lim (U r) fun _ => ⊥)
    rw [T.lim_bot, Submodule.map_bot, ← (sameU r).eq (.of_eq (Submodule.map_bot (ι.compLeft (Fin k)))), T.G.map_eq (f := ι.compLeft (Fin k)) inj.comp_left] at e
    exact (α.limitSubmodule_bot_le_length _).trans (e ▸ (u r).size t)
  exact ((Same.of_eq rfl).eq α.sub_bot).trans_le ((α.len_sub_le _ _).trans (len sameN ▸ n.size t))

end FormsAsCovers.Summit.Robustness.Bridge
