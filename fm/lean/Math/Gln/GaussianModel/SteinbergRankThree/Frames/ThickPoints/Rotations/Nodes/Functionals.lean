import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Degree
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {p : Hs} {ρ n : ℕ} {M η : ℝ}

@[ext] structure Quad where
  val : Fin 2 ⊕ Fin 2 → Cl

@[reducible] instance : Leaf Quad where
  Var := Fin 2 ⊕ Fin 2
  coord := Quad.val
  walls := ∅
  isWall := by simp
  coord_injective _ _ := Quad.ext
  exists_coord x := iff_of_true ⟨⟨x⟩, rfl⟩ (by simp)
  bdd := by simp

namespace Quad

instance instZero : Zero Quad := ⟨⟨0⟩⟩

@[simp] theorem coord_eq (x : Quad) : coord x = x.val := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl

theorem isFn {f : P → Quad} (h : ∀ j, IsFn 𝕜 fun z => (f z).val j) : IsFn 𝕜 f := isFn_iff.2 ⟨h, nofun⟩
theorem mem_region {x : Quad} : x ∈ region Quad 0 ↔ ∀ j, ‖x.val j‖₊ ≤ 1 := (and_iff_left (by nofun)).trans (by simp)
theorem zero_mem : 0 ∈ region Quad 0 := by simp [mem_region]

def chart (p : Hs) (y : Hs × Hs) : Quad := ⟨Sum.elim (fun k => coord y.1 k - coord p k) fun k => coord y.2 k - coord p k⟩

theorem chart_mem {y z r} (a : y ∈ disc p r) (b : z ∈ disc p r) : chart p (y, z) ∈ disc 0 r := by
  rintro (j | j); exacts [by simpa [chart] using a j, by simpa [chart] using b j]

end Quad

structure Trial (p : Hs) (ρ : ℕ) where
  w : Hs
  F : Quad → Cl
  near : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))
  isFn : IsFn ⊥ F
  le : ∀ x ∈ disc 0 ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1)), ‖F x‖₊ ≤ 1

def Nearly (M : ℝ) (S T : σ → Set (Trial p ρ → Cl)) : Prop := ∃ 𝕜 c, IsCount c ∧ ∀ᶠ i in σ.𝒰, ∀ Λ ∈ T i,
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → Hs → Cl) (L : ι → Trial p ρ → Cl), (∀ a, Grows 𝕜 (c i) (r a)) ∧ (∀ a, L a ∈ S i) ∧
    ∀ x, ‖Λ x - ∑ a, r a x.w * L a x‖₊ ≤ size M i

variable {S S' T : σ → Set (Trial p ρ → Cl)}

theorem mem_of_near {w} (h : p ∈ region Hs ρ) (k : w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))) : w ∈ region Hs ρ := disc_subset_of_region h <| disc_mono (by
  rw [← inv_pow]; exact pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ one_lt_ell.le) (by omega)) k

theorem Nearly.trans (hp : p ∈ region Hs ρ) (h : Nearly M S T) : ∃ M', ∀ S', Nearly M' S' S → Nearly M S' T := by
  obtain ⟨𝕜, c, hc, h⟩ := h
  obtain ⟨t, ht⟩ := (hc.mul_const (ρ + 1)).pow_le_size ℓ
  refine ⟨M - t, fun S' ⟨𝕜', c', hc', h'⟩ => ⟨𝕜 ⊔ 𝕜', _, hc.add hc', ?_⟩⟩
  filter_upwards [h, h', ht] with i h h' ht Λ m
  obtain ⟨ι, _, r, L, g, m, e⟩ := h Λ m
  choose κ _ r' L' g' m' e' using fun a => h' _ (m a)
  refine ⟨Σ a, κ a, inferInstance, fun a w => r a.1 w * r' a.1 a.2 w, fun a => L' a.1 a.2,
    fun a => ((g _).mono le_sup_left le_rfl).mul ((g' ..).mono le_sup_right le_rfl), fun a => m' .., fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (∑ a, r a x.w * L a x), Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  refine nnnorm_add_le_of_le (e x) (nnnorm_sum_le_of_forall_le fun a _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub]
  grw [nnnorm_mul, e', (g a).le (mem_of_near hp x.near), ht, ← size_add, add_sub_cancel]

def jets (o : σ → ℕ) (y : Hs → Quad) (G : Trial p ρ → Quad → Cl) (i : σ) : Set (Trial p ρ → Cl) := range fun α x => jetOf (o i) (y x.w) (G x) α

variable (p ρ) in
def Stays (δ : Dˣ) : Prop := ∀ w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2)), unitMat δ • w ∈ disc p ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))

def Reach (η : ℝ) (n : ℕ) (T : σ → Set (Trial p ρ → Cl)) : Prop := ∀ M, ∃ Δ : Finset Dˣ, Δ.card ≤ n ∧
  Nearly M (fun i => {Λ | ∃ δ ∈ Δ, Stays p ρ δ ∧ Λ ∈ jets (expo η) (fun w => .chart p (unitMat δ • p, unitMat δ • w)) Trial.F i}) T

namespace Reach

theorem of_nearly (hp : p ∈ region Hs ρ) (h : ∀ M, ∃ S, Reach η n S ∧ Nearly M S T) : Reach η n T := fun M =>
  let ⟨_, a, b⟩ := h M; let ⟨M', b⟩ := b.trans hp; (a M').imp fun _ => .imp_right (b _)

protected theorem iUnion {ι : Type} [Fintype ι] {S : ι → σ → Set (Trial p ρ → Cl)} (h : ∀ j, Reach η n (S j)) :
    Reach η (Fintype.card ι * n) fun i => {Λ | ∃ j, Λ ∈ S j i} := fun M => by
  classical
  choose Δ l 𝕜 c hc h using (h · M)
  choose C hC using hc
  refine ⟨Finset.univ.biUnion Δ, Finset.card_biUnion_le_card_mul _ _ _ fun j _ => l j, Finset.univ.sup 𝕜, _, IsCount.N.const_mul (Finset.univ.sup C), ?_⟩
  filter_upwards [eventually_all.2 h, eventually_all.2 hC] with i h hC Λ ⟨j, m⟩
  obtain ⟨κ, _, r, L, g, m, e⟩ := h j Λ m
  have u := Finset.mem_univ j
  exact ⟨κ, _, r, L, fun a => (g a).mono (Finset.le_sup u) ((hC j).trans (Nat.mul_le_mul_right _ (Finset.le_sup u))),
    fun a => (m a).imp fun _ => .imp_left fun m => Finset.mem_biUnion.2 ⟨j, u, m⟩, e⟩

theorem pull (hp : p ∈ region Hs ρ) {o : σ → ℕ} (ho : IsCount o) {G : Trial p ρ → Quad → Cl} (hG : ∀ x, ∃ 𝕜, IsFn 𝕜 (G x)) {Φ : Hs → Quad → Quad}
    (hΦ : IsFn 𝕜 fun z : Hs × Quad => Φ z.1 z.2) {q} (hq : q ∈ region Quad 0) (h : Reach η n (jets o (Φ · q) G)) :
    Reach η n (jets o (fun _ => q) fun x y => G x (Φ x.w y)) := by
  obtain ⟨𝕜', k, l⟩ := ((Coef.eventually_has q).and (eventually_ge_atTop 𝕜)).exists
  have a := hΦ.mono l
  obtain ⟨c, g⟩ := exists_grows_monomialAt (a.comp (isFn_fst.prodMk (isFn_point k))) a
  refine of_nearly hp fun M => ⟨_, h, 𝕜', _, ho.const_mul (c + 1), .of_forall fun i => forall_mem_range.2 fun d => ?_⟩
  refine ⟨Jet Quad (o i), inferInstance, fun e w => jetPull _ (Φ w) q d e, _, fun e => ⟨?_, fun {R w} m => ?_⟩, mem_range_self, fun x => ?_⟩
  · exact isFn_coeff_taylor (F := fun w => monomialAt (Φ w q) e.1 ∘ Φ w) (g e.1).isFn (isFn_point k) _
  · obtain ⟨𝕜'', k, l⟩ := ((Coef.eventually_has w).and (eventually_ge_atTop 𝕜')).exists
    replace g := (g e.1).mono l (Nat.mul_le_mul_left c e.2.le)
    have f := g.isFn.comp ((isFn_point k).prodMk isFn_id)
    have b (y) (k : y ∈ region Quad 0) := NNReal.coe_le_coe.2 (g.le (z := (w, y)) (mem_region_prod.2 ⟨m, region_mono R.zero_le k⟩))
    refine NNReal.coe_le_coe.1 ((norm_jetOf_le f b hq d).trans ?_)
    push_cast
    rw [← pow_add]; exact pow_le_pow_right₀ Jet.one_le_ell (by nlinarith [Nat.zero_le (o i * R)])
  · obtain ⟨𝕜'', k, l⟩ := ((Coef.eventually_has x.w).and (eventually_ge_atTop 𝕜)).exists
    have := congrFun (jetPull_mulVec (φ := Φ x.w) (z := q) ((hΦ.mono l).comp ((isFn_point k).prodMk isFn_id)) (hG x).choose_spec) d
    simp [← this, Matrix.mulVec, dotProduct]

end Reach

end SteinbergRankThree.Rotations
