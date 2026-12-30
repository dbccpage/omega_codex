import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ChartGraph
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LosTheoremKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.PresentationComparison

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule MulOpposite
open FormsAsCovers.Blur.True (Polarised)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (move moveHom lies_move)
open scoped ENNReal
variable {P I K ι : Type} [Fintype ι] [Divisors P] {d e : ℕ} [NeZero e] {X : Summit.Model P d} [OpField K] {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} {Y : Polarised K Unit e}
  {f : Y.F →ₒ X.self.Fn} (h : Z.Holds f Y.tower Q)
local notation "𝔽" => X.self.Fn

section
variable {R N A : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (act : X.self.Fn →+* Module.End R N) (g : ι → N →ₗ[R] A) (z : ι → X.self.Fn) (y : X.self.Fn)

def relation (W : Submodule R N) : Submodule R (A × N) :=
  ((pi .univ fun _ : ι => W).prod ⊤ ⊓ (act y).range.comap (LinearMap.snd .. - (∑ i, act (z i) ∘ₗ .proj i) ∘ₗ .fst ..)).map (.prodMap (∑ i, g i ∘ₗ .proj i) .id)

theorem mem_relation {W p} : p ∈ relation act g z y W ↔ ∃ ξ : ι → N, (∀ i, ξ i ∈ W) ∧ p.2 - ∑ i, act (z i) (ξ i) ∈ (act y).range ∧ ∑ i, g i (ξ i) = p.1 := by
  simp [relation, Prod.ext_iff, and_assoc, -LinearMap.mem_range, ← and_assoc]

theorem map_difference (W U : Submodule R N) (f : ι → Module.End R N) :
    ((pi .univ fun _ : ι => W).prod U).map (LinearMap.snd .. - (∑ i, f i ∘ₗ .proj i) ∘ₗ .fst ..) = U ⊔ ⨆ i, W.map (f i) := by
  classical
  refine le_antisymm ?_ (sup_le (fun ξ m => ⟨(0, ξ), ⟨zero_mem _, m⟩, by simp⟩) (iSup_le fun i => ?_)) <;> rintro _ ⟨ξ, m, rfl⟩
  · exact sub_mem_sup m.2 (Set.mem_of_eq_of_mem (LinearMap.sum_apply ..) (sum_mem_iSup fun i => mem_map_of_mem (m.1 i trivial)))
  exact ⟨(-Pi.single i ξ, 0), ⟨neg_mem (le_comap_single_pi (fun _ => W) m), zero_mem _⟩, by simp [Pi.single_apply, apply_ite]⟩

theorem relation_stable {W W' : Submodule R N} {s : Module.End R A} {r : Module.End R N} (a : ∀ i ξ, s (g i ξ) = g i (r ξ)) (b : ∀ ξ, r (act y ξ) = act y (r ξ))
    (c : ∀ i ξ, r (act (z i) ξ) = act (z i) (r ξ))
    (le : W ≤ W'.comap r) : relation act g z y W ≤ (relation act g z y W').comap (s.prodMap r) := fun p m => by
  obtain ⟨ξ, m, ⟨v, k⟩, e⟩ := (mem_relation ..).1 m
  exact (mem_relation ..).2 ⟨(r <| ξ ·), (le <| m ·), ⟨r v, by rw [← b, k]; simp [c]⟩, by simp [← e, a]⟩
end

variable {c : LevelIndexing I} {R N A : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] {T : Limit R}
  {act : ∀ q, X.self.Fn →+* Module.End (R q) (N q)} {Γ} (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ) {M M' : Type} [AddCommGroup M] [Module (∀ q, R q) M] [AddCommGroup M']
  [Module (∀ q, R q) M'] {S : Shadow M T A} {ω t : ℚ}

theorem _root_.FormsAsCovers.Summit.Robustness.Relates.eventually {S' : Shadow M' T N} {r U V U' V' δ δ' r₀ U₀ V₀ U₀' V₀'} (k : Relates T.G r U V U' V' δ) (lt : δ < δ') (x : (S.prod S').IsUltralimitOf r₀ r)
    (a : S.IsUltralimitOf U₀ U) (b : S.IsUltralimitOf V₀ V) (a' : S'.IsUltralimitOf U₀' U') (b' : S'.IsUltralimitOf V₀' V') : ∀ᶠ q in T.𝒰, Relates (T.ℓ q) (r₀ q) (U₀ q) (V₀ q) (U₀' q) (V₀' q) δ' := by
  have le {g x} (e : x = ulim T.𝒰 g) (l : x ≤ δ) := (tendsto_ultralimit₂ T.𝒰 g).eventually_le_const (e ▸ l.trans_lt lt)
  filter_upwards [le (a.len ((x.inf_comap (S.snd S') a').map (S.fst S'))) k.1, le (a'.len ((x.inf_comap (S.fst S') a).map (S.snd S'))) k.2,
    le (((x.inf_comap (S.fst S') b).map (S.snd S')).len b') k.3, le (((x.inf_comap (S.snd S') b').map (S.fst S')).len b) k.4] with q using .mk

namespace Widths.Lattices
abbrev shadow (t : ℚ) : Shadow L.action.Far T N := ⟨L.action.far, c.row Q Γ t, L.finite t, L.action.ker_far ▸ L.isEven t⟩

omit [NeZero e] in
theorem is_sub {U} (near : T.len U (c.row Q Γ t) = 0) : (L.shadow t).IsUltralimitOf U (L.action.sub U) := ⟨near, (L.action.same_sub U).symm⟩

theorem maps_good {a z} (good : z ∈ (Terms.good Z Q f).sec a) (J t) :
    (L.shadow t).Maps (L.shadow (a + t)) (fun q => act q (QuaternionForms.move J (Terms.seq f z (c.term q)))) ((L.ambient h).act (QuaternionForms.move J (Terms.lim f z))) :=
  ⟨good.2 (L.move J) t, fun ξ _ => (congrArg (L.action.hom · _) ((Diagonal.True.hom_move (UltraPower.map late f) J _).trans
    (by rw [← Terms.mk_seq]; exact Blur.Steady.move_mk ..))).trans (L.action.hom_far (QuaternionForms.move J <| Terms.seq f z ·) ξ)⟩

set_option maxHeartbeats 800000 in
theorem exists_share {j} (C : Chart Y.Lim j) {z : Fin (j + 1) → ℕ → 𝔽} (terms : ∀ i, UltraPower.mk late (z i) = UltraPower.map late f (C.E i 0 * C.L t))
    {g : Fin (j + 1) → ∀ q, N q →ₗ[R q] A q} {ψ : Fin (j + 1) → (L.ambient h).Γ ω →ₗ[∀ q, R q] M} (near : ∀ i, T.len (fun q => (c.row Q Γ ω q).map (g i q)) S.top = 0)
    (eq : ∀ i ξ m, ψ i ⟨L.action.far ξ, ξ, m, rfl⟩ = S.far (T.map (g i) ξ)) : ∃ y : I → 𝔽, Filter.Tendsto (‖y ·‖) T.𝒰 (𝓝 0) ∧
      ∀ x : I → 𝔽, Filter.Tendsto (‖x ·‖) T.𝒰 (𝓝 0) → (∀ q, letI U := c.row Q Γ t q ⊔ ⨆ i, (c.row Q Γ ω q).map (act q (z i (c.term q)))
        T.ℓ q U (act q (x q)).range ≤ T.ℓ q U (act q (y q)).range) → (S.prod (L.shadow t)).IsUltralimitOf
        (fun q => relation (act q) (g · q) (z · (c.term q)) (x q) (c.row Q Γ ω q) ⊓ (c.row Q Γ t q).comap (.snd ..))
        ((C.graph ψ t).range ⊓ ((L.ambient h).Γ t).comap (.snd ..)) := by
  let B (t) : Shadow (T.Space N) T N := ⟨.id, c.row Q Γ t, L.finite t, by simp⟩
  have top (t) : (B t).IsUltralimitOf (c.row Q Γ t) (T.G.closure (T.lim (c.row Q Γ t))) := ⟨T.len_of_le fun _ => le_rfl, (Same.closure _).symm.trans (.of_eq (Submodule.map_id _).symm)⟩
  let φ : (Fin (j + 1) → T.Space N) × T.Space N →ₗ[∀ q, R q] L.action.Far :=
    L.action.far ∘ₗ (LinearMap.snd .. - (∑ i, L.action.ops (z i) ∘ₗ .proj i) ∘ₗ .fst ..)
  obtain ⟨y, null, key⟩ := (((top ω).pi (Fin (j + 1))).prod (top t)).exists_ker (φ := φ)
    (g := fun q => LinearMap.snd .. - (∑ i, act q (z i (c.term q)) ∘ₗ .proj i) ∘ₗ .fst ..) L.action <| LinearMap.ext <| T.cls_surjective.forall.2 fun x => congrArg L.action.far <| by
    refine (congrArg (_ - ·) ((LinearMap.sum_apply ..).trans (map_sum T.cls (fun i q => act q (z i (c.term q)) ((x q).1 i)) _).symm)).trans
      ((map_sub T.cls (x · |>.2) _).symm.trans (congrArg _ (funext fun q => by simp)))
  have maps : (((B ω).pi (Fin (j + 1))).prod (B t)).Maps (S.prod (L.shadow t)) (fun q => .prodMap (∑ i, g i q ∘ₗ .proj i) .id)
      (.prodMap (S.far ∘ₗ ∑ i, T.map (g i) ∘ₗ .proj i) L.action.far) := by
    refine ⟨bot_unique ((ultralimit_mono₂ fun q => ?_).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun i _ => near i)).le), T.cls_surjective.forall.2 fun x _ =>
      Prod.ext (congrArg S.far ((LinearMap.sum_apply ..).trans ((map_sum T.cls (fun i q => g i q ((x q).1 i)) _).symm.trans (congrArg _ (funext fun q => by simp))))) rfl⟩
    dsimp only
    rw [LinearMap.prodMap_map_prod, (T.ℓ q).prod, Submodule.map_id, (T.ℓ q).eq_zero (le_refl (c.row Q Γ t q)), add_zero]
    refine ((T.ℓ q).mono_left ?_).trans ((T.ℓ q).iSup_le_sum ..)
    rintro _ ⟨ξ, m, rfl⟩; rw [LinearMap.sum_apply]; exact sum_mem_iSup fun i => mem_map_of_mem (m i trivial)
  have val (i ξ) : (L.ambient h).act (C.E i 0) ((L.ambient h).act (C.L t) (L.action.far ξ)) = L.action.far (L.action.ops (z i) ξ) := by
    rw [← L.action.hom_far, terms]; exact Ambient.act_mul ..
  refine ⟨y, null, fun x null dvd => ?_⟩
  convert (key x null fun q => by rw [map_difference]; exact dvd q).map maps using 1
  · funext q; ext ⟨u, v⟩; simp only [relation, mem_inf, mem_map, mem_prod, mem_top, and_true, mem_comap, Prod.exists, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq]
    exact ⟨fun ⟨⟨a, b, ⟨m, k⟩, e, f⟩, l⟩ => ⟨a, b, ⟨⟨m, f ▸ l⟩, k⟩, e, f⟩, fun ⟨a, b, ⟨⟨m, l⟩, k⟩, e, f⟩ => ⟨⟨a, b, ⟨m, k⟩, e, f⟩, f ▸ l⟩⟩
  have graph (ξ : Fin (j + 1) → T.Space N) (m : ∀ i, ξ i ∈ T.G.closure (T.lim (c.row Q Γ ω))) :
      C.graph ψ t (fun i => ⟨_, ξ i, m i, rfl⟩) = (S.far (∑ i, T.map (g i) (ξ i)), L.action.far (∑ i, L.action.ops (z i) (ξ i))) := by
    rw [map_sum, map_sum]
    exact (C.graph_apply (A := L.ambient h) ψ _).trans (congrArg₂ Prod.mk (Finset.sum_congr rfl fun i _ => eq i _ (m i)) (Finset.sum_congr rfl fun i _ => val i (ξ i)))
  have ker (ξ v) : (ξ, v) ∈ φ.ker ↔ L.action.far v = L.action.far (∑ i, L.action.ops (z i) (ξ i)) := by simp [φ, sub_eq_zero]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨ξ, rfl⟩, v, m, e⟩
    choose x k far using fun i => (ξ i).2
    obtain rfl : (fun i => ⟨_, x i, k i, rfl⟩) = ξ := funext fun i => Subtype.ext (far i)
    rw [graph x k] at e ⊢
    exact ⟨(x, v), ⟨⟨fun i _ => k i, m⟩, (ker ..).2 e⟩, Prod.ext (congrArg S.far (LinearMap.sum_apply ..)) e⟩
  rintro _ ⟨⟨ξ, v⟩, ⟨⟨a, b⟩, e⟩, rfl⟩
  exact ⟨⟨_, (graph ξ (a · trivial)).trans (Prod.ext (congrArg S.far (LinearMap.sum_apply .univ (fun i => T.map (g i) ∘ₗ .proj i) ξ)).symm ((ker ..).1 e).symm)⟩, v, b, rfl⟩
end Widths.Lattices
end FormsAsCovers.Summit.Robustness.Bridge
