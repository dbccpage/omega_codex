import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.BoundedRank

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Blur.ModuleRanks Submodule FormsAsCovers.Summit.Robustness.Bridge Layer
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od)
open QuaternionForms (Gauge consts)
open scoped ENNReal
variable {K Λ β Ω : Type} [Fintype β] [DecidableEq β] [OpField K] [Ring Λ] {e k J : ℕ} [NeZero e] {Y : Blur.True.Polarised K Unit e} {G : Gauge Λ} {M M' : Presentation Y.Lim Λ k}
  {t : ℚ} {S C : Set (Row Y.Lim k Ω)} {μ : ScaledLengthModel Y}

open Classical in
def flat (_ _ : ℚ) (s : Y.Lim) : consts Y.Lim := if h : s ∈ consts _ then moveConsts even ⟨s, h⟩ else 0

def AreConst (S : Set (Row Y.Lim k Ω)) : Prop := ∀ x ∈ S, x.deg = 0 ∧ ∀ ω i, x.q ω i ∈ consts Y.Lim

theorem flat_oddEmbedding {a b} {s : Y.Lim} (m : s ∈ consts _) : flat a b (od s) = moveConsts even (moveConsts odd ⟨s, m⟩) := dif_pos (moveConsts odd ⟨s, m⟩).2

variable (M) in
abbrev spansOn (U : Option (Fin k) → Submodule Λ (Fin k → M.W)) (π : ℚ → ℚ → Y.Lim → consts Y.Lim) (S : Set (Row Y.Lim k Ω)) (t : ℚ) :=
  ⨆ x ∈ S, (U x.src).map (.pi fun ω => lin M.const fun i => π (t - x.deg) t (od (x.q ω i)))

variable (M Ω) in
abbrev spare := (entrywise Ω M).comp (moveConsts (Layer.lift even))

theorem spare_one (t) : spare Ω M (μ.π t t 1) = entrywise Ω M (μ.π t t 1) :=
  congrArg (entrywise Ω M) ((model_move μ.is μ.full even (μ.𝓡.one_mem' t)).symm.trans (by rw [map_one]))

variable (M μ t) in
structure IsCorner (A B : Submodule Λ (Ω → M.W)) : Prop where
  stable (c) : A ≤ A.comap (spare Ω M c)
  eq : A.map (entrywise Ω M (μ.π t t 1)) = B

theorem AreConst.corner (h : AreConst S) {U : Option (Fin k) → _} (shut : ∀ r, IsConstantStable M.const (U r)) : IsCorner M t μ (spansOn M U flat S t) (spansOn M U μ.π S t) := by
  have comm {x} (i : x ∈ S) (ω j c) : Commute (moveConsts (Layer.lift even) c) (flat (t - x.deg) t (od (x.q ω j))) := by
    rw [flat_oddEmbedding ((h x i).2 ω j)]
    refine Subtype.ext <| Apart.comm <| (QuaternionForms.lies_move _ (Nominal.lies c.1)).apart (QuaternionForms.lies_move even (Grand.Variety.lies_range_odd_oddEmbedding _)) <| Set.disjoint_left.2 ?_
    rintro _ ⟨u, -, rfl⟩; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := TestsBoundedBy.even_or_odd u <;> simp
  refine ⟨fun c => iSup₂_le fun x i => map_le_iff_le_comap.2 fun w j => mem_iSup_of_mem x (mem_iSup_of_mem i ⟨_, shut _ (c := moveConsts (Layer.lift even) c)
    ((QuaternionForms.lies_move _ (Nominal.lies c.1)).mono ?_) w j, funext fun ω => (lin_right ..).symm.trans <|
      .trans (by simp only [(comm i ω _ c).eq]) (lin_left M.const (moveConsts (Layer.lift even) c) (fun j => flat (t - x.deg) t (od (x.q ω j))) w).symm⟩), ?_⟩
  · rintro _ ⟨u, -, rfl⟩; obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := TestsBoundedBy.even_or_odd u <;> simp [unshared]
  simp only [← spare_one, Submodule.map_iSup]
  refine biSup_congr fun x i => (map_lin M _ _ (moveConsts (Layer.lift even) (μ.π t t 1))).trans ?_
  congr 2; ext1 ω; congr 1; ext1 j
  have c := (moveConsts odd ⟨_, (h x i).2 ω j⟩).2
  rw [(comm i ..).eq, ← model_move μ.is μ.full even (μ.𝓡.one_mem' t), map_one, (h x i).1, sub_zero, flat_oddEmbedding ((h x i).2 ω j)]
  exact Subtype.ext (μ.is.const c (μ.full _ c) t).symm

theorem corner_pi {A : Submodule Λ M.W} (h : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) : IsCorner M t μ (pi .univ fun _ : Ω => A) (pi .univ fun _ => A.map (M.const (μ.π t t 1))) :=
  ⟨fun _ _ m i j => h _ _ (m i j), Bridge.map_pi ..⟩

namespace IsCorner
variable {A B A' B' : Submodule Λ (Ω → M.W)} (h : IsCorner M t μ A B)
include h

theorem sup (k : IsCorner M t μ A' B') : IsCorner M t μ (A ⊔ A') (B ⊔ B') :=
  ⟨fun c => sup_le ((h.1 c).trans (comap_mono le_sup_left)) ((k.1 c).trans (comap_mono le_sup_right)), by rw [Submodule.map_sup, h.2, k.2]⟩

variable [Fintype Ω] (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (top : t ≤ μ.τ)
include fin top

theorem le (k : IsCorner M t μ A' B') : .ofReal (μ.ν * max (t : ℝ) 0 ^ e) * G A A' ≤ G B B' := by
  rw [← h.2, ← k.2, ← spare_one, ← μ.is.rank top, ← gauge_consts _ h.1 k.1 (gauge_ne_top fin _ _)]; exact G.anti_right (map_le_iff_le_comap.2 (k.1 _))

theorem same {V : Body Λ k Y} {Z} {φ : ℚ → Fin J → _} (tie : V.IsDirectSumOfModel G M Z μ φ) (eq : J * μ.ν = 1) {W} (near : ∀ l, G (A.map ((φ t l).compLeft Ω)) W = 0)
    (size : G W ⊥ ≤ .ofReal (max (t : ℝ) 0 ^ e) * G A ⊥) : Same G (⨆ l, B.map ((φ t l).compLeft Ω)) W := by
  have fix (l) : B.map ((φ t l).compLeft Ω) = A.map ((φ t l).compLeft Ω) := by
    rw [← h.2, ← map_comp]; exact congrArg (map · A) (LinearMap.ext fun ξ => funext fun ω => (tie.comm (μ.𝓡.one_mem' t) top top l (ξ ω)).symm.trans (by rw [map_one]; rfl))
  simp only [fix]
  refine same_of_long (by simpa) (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gauge_ne_top fin _ _)) size) (size.trans ?_)
  rw [← one_mul (_ ^ e), ← eq, mul_assoc, ENNReal.ofReal_mul J.cast_nonneg, mul_assoc, ← map_total, G.map_left]
  grw [h.le fin top ⟨fun _ => bot_le, Submodule.map_bot _⟩, ← h.2, G.map_left]
  refine le_trans (by simp) ((G.pi (fun _ : Fin J => A) fun _ => (entrywise Ω M (μ.π t t 1)).ker).ge.trans (G.anti_right fun ξ z l _ => funext fun ω => ?_))
  exact tie.ker (ξ := (ξ · ω)) top (by simpa using congrFun (show total Ω (φ t) ξ = 0 from z) ω) l
end IsCorner

theorem sup_frames [Fintype Ω] {V : Body Λ k Y} {Z} {φ : ℚ → Fin J → _} (tie : V.IsDirectSumOfModel G M Z μ φ) (top : t ≤ μ.τ) (A : Submodule Λ (Ω → M.W)) :
    ⨆ l, (A ⊔ pi .univ fun _ => Z.map (M.const (μ.π t t 1))).map ((φ t l).compLeft Ω) = (⨆ l, A.map ((φ t l).compLeft Ω)) ⊔ pi .univ fun _ => ⨆ l, Z.map (φ t l) := by
  classical
  have fix (l) : φ t l ∘ₗ M.const (μ.π t t 1) = φ t l := LinearMap.ext fun ξ => (tie.comm (μ.𝓡.one_mem' t) top top l ξ).symm.trans (by rw [map_one]; rfl)
  simp only [Submodule.map_sup, iSup_sup_eq, Bridge.map_pi, ← map_comp, fix]
  simp only [← iSup_map_single, Submodule.map_iSup]; rw [iSup_comm]

theorem isShut_const_pi {A : Submodule Λ M.W} (h : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) : IsConstantStable M.const (pi .univ fun _ : Fin k => A) := fun _ _ _ m i j => h _ _ (m i j)

theorem AreConst.spans (h : AreConst S) : IsCorner M t μ (Robustness.spans M flat S t) (Robustness.spans M μ.π S t) := h.corner (U := (·.elim ⊤ (coeffs M))) (isShut_const_elim M)

theorem rest_flat [Fintype Ω] (s : AreConst S) (c : AreConst C) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (top : 1 ≤ μ.τ) {A : Submodule Λ M.W} (h : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) :
    .ofReal μ.ν * (Formal.mk 0 S C).rest M G A flat 1 ≤ (Formal.mk 0 S C).rest M G A μ.π 1 := by
  have := (s.spans (M := M) (t := 1) (μ := μ)).le fin top (c.spans.sup (s.corner (U := fun _ => pi .univ fun _ => A) fun _ => isShut_const_pi h))
  rw [Rat.cast_one, max_eq_left zero_le_one, one_pow, mul_one] at this
  simp only [Formal.rest, sub_zero]; exact this

theorem rest_onto {p} (o : Onto M M' p) (P : Formal Y.Lim k) (A π) : P.rest M' G (A.map p) π t =
    G (spans M π P.gen (t - P.e)) ((spans M π P.rel (t - P.e) ⊔ pi .univ fun _ => p.ker) ⊔ spansOn M (fun _ => pi .univ fun _ => A) π P.gen (t - P.e)) := by
  rw [sup_right_comm, ← LinearMap.ker_compLeft, ← comap_map_eq, ← G.map_left, Submodule.map_sup, o.spans, o.spans]
  refine congrArg (G _ <| _ ⊔ ·) ?_
  simp only [Submodule.map_iSup, ← Bridge.map_pi, ← map_comp]
  exact biSup_congr fun _ _ => congrArg (map · _) (LinearMap.ext fun _ => funext (by simp [Layer.lin, o.const]))

theorem rest_sum {N : β → _} {p} (h : IsSum M N p) (P : Formal Y.Lim k) {A} {B : ∀ b, Submodule Λ (N b).W} (le : ∀ b, ∀ ξ ∈ A, p ξ b ∈ B b) (π) :
    ∑ b, P.rest (N b) G (B b) π t ≤ P.rest M G A π t := by
  refine (G.pi ..).ge.trans (le_trans (G.mono (h.map_spans π P.gen _).ge ((Submodule.map_sup ..).trans_le (sup_le ((h.map_spans π P.rel _).trans_le (pi_mono fun _ _ => le_sup_left))
    (map_le_iff_le_comap.2 (iSup₂_le fun x i => ?_))))) (G.map_le ..))
  rintro _ ⟨ξ, m, rfl⟩ b -
  exact mem_sup_right (mem_iSup_of_mem x (mem_iSup_of_mem i ⟨fun i => p (ξ i) b, fun i j => le b _ (m i j), funext (by simp [Layer.lin, h.const])⟩))

end FormsAsCovers.Summit.Robustness.Middle
