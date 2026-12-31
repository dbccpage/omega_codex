import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ChartRelation

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule
open FormsAsCovers.Blur.True (Polarised IsScalar)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (Gauge)
variable {K Λ ν V W : Type} [Fintype ν] [DecidableEq ν] {e j J k l l' : ℕ} [NeZero e] [OpField K] {Y : Polarised K Unit e} [Ring Λ] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W] (ε : Fin (j + 1) ≃ ν × Fin J) {G : Gauge Λ} {a t : ℚ}

omit [DecidableEq ν] in
theorem Same.pi {U U' : Submodule Λ V} (s : Same G U U') : Same G (.pi .univ fun _ : ν => U) (.pi .univ fun _ => U') := ⟨by simp [s.1], by simp [s.2]⟩

def copy (φ : Fin J → W →ₗ[Λ] V) (i : Fin (j + 1)) : W →ₗ[Λ] ν → Unit → V := .single Λ (fun _ => Unit → V) (ε i).1 ∘ₗ .pi fun _ => φ (ε i).2

theorem sum_copy (φ : Fin J → W →ₗ[Λ] V) (ξ : _ → W) (n o) : (∑ i, copy ε φ i (ξ i)) n o = ∑ l, φ l (ξ (ε.symm (n, l))) := by
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]; simp [copy, Finset.sum_apply n]

theorem left_copy {A : Ambient Y.Lim Λ} (φ : Fin J → A.Γ t →ₗ[Λ] V) (U) :
    Chart.left (copy ε φ) U = pi .univ fun _ => ⨆ l, ((U.comap (A.Γ t).subtype).map (.pi fun _ : Unit => .id)).map ((φ l).compLeft _) := by
  rw [Chart.left, ← ε.symm.iSup_comp, iSup_prod, ← iSup_map_single]
  simp only [copy, ε.apply_symm_apply, Submodule.map_iSup, ← map_comp]; rfl

namespace Body.IsDirectSumOfModel
variable {A : Ambient Y.Lim Λ} {X : Scheme Y.Lim k l} {T : ℚ} {I : X.Input A T} {𝓓 : Finset ℚ} {S : Scheme.Size k l l' 𝓓} {B : Body Λ (S.K + 1) Y} {μ : ScaledLengthModel Y}
  {φ : ℚ → Fin J → A.Γ X.ω →ₗ[Λ] B.V} (h : B.IsDirectSumOfModel G (((A.whole X.ω).joint (I.line <| S.index ·)).side false) I.map.ker μ φ)
include h

omit [Fintype ν] [NeZero e] in
theorem comm_copy {b z} (m : z ∈ μ.𝓡.sec (b - a)) (la : a ≤ μ.τ) (lb : b ≤ μ.τ) (i ξ) :
    ((B.act z).compLeft Unit).compLeft ν (copy ε (φ a) i ξ) = copy ε (φ b) i ((A.whole X.ω).const (μ.π a b z) ξ) := funext₂ fun n _ => by
  obtain rfl | ne := eq_or_ne n (ε i).1
  exacts [by simpa [copy] using! h.comm m la lb _ ξ, by simp [copy, ne]]

theorem fits {C : Chart Y.Lim j} (source : C.L t * μ.π t t 1 = C.L t) (le : t ≤ μ.τ) : C.Fits t (copy ε (φ t)) (μ.π t t 1) :=
  ⟨source, fun i ξ => (h.comm_copy ε (μ.𝓡.one_mem' t) le le i ξ).symm.trans (by rw [map_one]; rfl), fun {ξ} z i => by
    simpa only [Prod.mk.eta, ε.symm_apply_apply] using! congrArg Subtype.val (h.ker le ((sum_copy ε (φ t) ξ ..).symm.trans (congrFun₂ z (ε i).1 ())) (ε i).2)⟩

theorem same_top {θ} (scalar : IsScalar θ) (pos : 0 ≤ a) (mem : θ ∈ μ.𝓡.sec a) (le : t + a ≤ μ.τ) :
    Same G (Chart.left (copy ε (φ (t + a))) (A.im (μ.π t (t + a) θ) (A.Γ X.ω))) (pi .univ fun _ => B.span {⟨none, a, fun _ _ => θ⟩} (t + a)) := by
  set M := ((A.whole X.ω).joint (I.line <| S.index ·)).side false
  rw [left_copy]
  refine .pi (.trans (.of_eq (iSup_congr fun l => congrArg (map ((φ (t + a) l).compLeft Unit)) ?_))
    (h.span (M := M) (M' := (I.present S).side false) (p := I.map) (by rintro _ rfl; exact ⟨pos, fun _ _ => mem⟩) le))
  refine .trans (congrArg _ ((Submodule.map_id _).symm.trans (((A.whole X.ω).range_const _).symm.trans (Submodule.map_top _).symm)))
    ((Slow.span_scalar M ⊤ (μ.π t (t + a) θ)).symm.trans ?_)
  simp only [spans, iSup_singleton, Row.span, Option.elim_none, add_sub_cancel_right, od, move_scalar scalar, pi_top]

theorem same_bot (size : X.l' = l') (o) (mem : ∀ r, 0 ≤ (I.present S).deg r ∧ ∀ i, (I.present S).q o r i ∈ μ.𝓡.sec ((I.present S).deg r)) (le : t ≤ μ.τ) :
    Same G (Chart.left (copy ε (φ t)) (X.rels A μ.π t ⊔ X.rows A μ.π T (I.Z o) t))
      (pi .univ fun _ => B.span (.range fun r => ⟨some r, (I.present S).deg r, fun _ => (I.present S).q o r⟩) t ⊔ pi .univ fun _ => B.nil t) := by
  let I' : X.Input A T := { I with toValues := A.whole X.ω, ker_le := by simp [Ambient.Values.ker] }
  have rel := h.span (M := ((A.whole X.ω).joint (I.line <| S.index ·)).side false) (M' := (I.present S).side o) (p := I.map)
    (A := .range fun r => ⟨some r, (I.present S).deg r, fun _ : Unit => (I.present S).q o r⟩) (Set.forall_mem_range.2 fun r => ⟨(mem r).1, fun _ => (mem r).2⟩) le
  have eq (M : Presentation Y.Lim Λ (S.K + 1)) (d : _ → ℚ) (q : _ → _ → Y.Lim) : spans M μ.π (.range fun r => ⟨some r, d r, fun _ : Unit => q r⟩) t =
      (Layer.rel M.const μ.π d q (coeffs M) t).map (.pi fun _ => .id) := by simp only [spans, iSup_range, Layer.rel, Submodule.map_iSup, ← map_comp]; rfl
  have key := (I'.rel_eq S size μ.is.isRep.zero o false t).trans (Submodule.map_id _)
  rw [(eq ..).trans (congrArg _ key)] at rel
  rw [left_copy]
  refine .pi (.trans (.of_eq (sup_of_le_left fun ξ m => ?_).symm) (rel.sup (h.nil le).pi))
  refine (mem_comap (f := .pi fun _ : Unit => .id) (x := ξ ())).1 (SetLike.le_def.1 (iSup_le fun l => ?_) (m () trivial))
  rintro _ ⟨ξ, m, rfl⟩
  exact mem_iSup_of_mem l ⟨_, ⟨(A.whole X.ω).const (μ.π t t 1) ξ, mem_sup_right (mem_sup_left ⟨ξ.1, I.ker_le o ⟨ξ, m, rfl⟩, rfl⟩), rfl⟩,
    funext fun _ => (h.comm (μ.𝓡.one_mem' _) le le l ξ).symm.trans (by rw [map_one]; rfl)⟩
end Body.IsDirectSumOfModel

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} {f : Y.F →ₒ X.self.Fn} [Consts K X.self.Fn] {c : LevelIndexing I}
  {S : I → Whole K X.self.Fn} {O : ∀ i, Set (S i).U} {base : ∀ i, Set (S i).Φ} {R N A : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)]
  [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] {τ : ∀ q, Times (S q.1) (R q) (N q) (A q)} {T : Limit R} {m : ℝ} (h : Z.IsFree Q f c (T.𝒰.map Prod.fst) O base m)
  (nested : T.IsNested)

namespace Realises
theorem is_span {M : Presentation Y.Lim (∀ q, R q) k} {null} (C : Realises c O base τ T M null) {Ω : Type} [Fintype Ω] {F : Set (Row (Terms f) k Ω)} (good : h.holds.good.Good F) (t) :
    (((C.lattices h nested).shadow t).pi Ω).IsUltralimitOf (rowSpan c.fst (pairs Z c O τ).x (C.lat Q) F t)
      (((C.lattices h nested).body h.holds (C.lat Q) (c.fst.row Q (lattice O τ ∅ C.nil))).span (Row.map (Terms.lim f) '' F) t) :=
  ⟨(C.lattices h nested).rowSpan_near _ (fun r _ => T.len_of_le fun q => by simpa [LevelIndexing.row, lattice] using (τ q).prod_le_pi ((C.le q).2 r)) good.1 (good.2 · · |>.2) t,
    .of_eq (((C.lattices h nested).body_span h.holds _ _ good.1 t).trans (map_comp ..).symm)⟩

variable {act : ∀ q, X.self.Fn →+* Module.End (R q) (N q)} {Γ} (L : Z.Lattices Q c.fst T.𝒰 T.ℓ act Γ) {E : Scheme Y.Lim k l} {T₀ : ℚ} {D : E.Input (L.ambient h.holds) T₀} {𝓓 : Finset ℚ}
  {s : Scheme.Size k l l' 𝓓} (C : Realises c O base τ T ((((L.ambient h.holds).whole E.ω).joint (D.line <| s.index ·)).side false) D.map.ker)
  (row : C.W = c.fst.row Q Γ E.ω) (far : ∀ ξ, L.action.far (C.ι ξ) = ξ.1) {μ : ScaledLengthModel Y} (F : Z.Framing Q f c O base T m μ J) (χ : Chart Y.Lim j)

abbrev copies (t : ℚ) := copy ε fun l => (C.lattices h nested).action.far ∘ₗ T.map (fun q => (τ q).mul (F.v t q.1 l)) ∘ₗ C.ι

include row far in
set_option maxHeartbeats 800000 in
theorem exists_relation (le : t ≤ μ.τ) {z : Fin (j + 1) → ℕ → X.self.Fn} (terms : ∀ i, UltraPower.mk late (z i) = UltraPower.map late f (χ.E i 0 * χ.L t)) :
    ∃ y : I × ℕ → X.self.Fn, Filter.Tendsto (‖y ·‖) T.𝒰 (𝓝 0) ∧ ∀ x : I × ℕ → X.self.Fn, Filter.Tendsto (‖x ·‖) T.𝒰 (𝓝 0) →
      (∀ q, letI U := c.fst.row Q Γ t q ⊔ ⨆ i, (c.fst.row Q Γ E.ω q).map (act q (z i (c.term q.1))); T.ℓ q U (act q (x q)).range ≤ T.ℓ q U (act q (y q)).range) →
      (((((C.lattices h nested).shadow t).pi Unit).pi ν).prod (L.shadow t)).IsUltralimitOf
        (fun q => relation (act q) (copy ε fun l => (τ q).mul (F.v t q.1 l)) (z · (c.term q.1)) (x q) (c.fst.row Q Γ E.ω q) ⊓ (c.fst.row Q Γ t q).comap (.snd ..))
        ((χ.graph (A := L.ambient h.holds) (C.copies ε h nested L F t) t).range ⊓ ((L.ambient h.holds).Γ t).comap (.snd ..)) := by
  have spans := C.steady.1.spans nested h.convex h.volumes h.holds.nonneg h.relative.lattices.runs
  refine L.exists_share h.holds χ terms (g := fun i q => copy ε (fun l => (τ q).mul (F.v t q.1 l)) i) (fun i => ?_) fun i ξ m => ?_
  · have := ((((C.lattices h nested).is_sub (spans.near (u := (F.v t · (ε i).2)) (F.exact t) (F.made t le · _))).pi Unit).pi ν).near
    refine bot_unique ((ultralimit_mono₂ fun q => (T.ℓ q).mono_left ?_).trans this.le)
    rintro _ ⟨ξ, m, rfl⟩ n - _ -
    obtain rfl | ne := eq_or_ne n (ε i).1
    exacts [⟨ξ, (congrFun row q).ge m, by simp [copy]⟩, by simp only [copy, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne ne]; exact zero_mem _]
  have e : C.ι ⟨L.action.far ξ, ξ, m, rfl⟩ = ξ := sub_eq_zero.1 ((L.isEven E.ω).eq_zero (sub_mem (T.G.le_closure_iff.2 ((C.same.1.trans (.of_eq (congrArg T.lim row))).1) ⟨_, trivial, rfl⟩) m)
    (by rw [map_sub, far, sub_self]))
  obtain ⟨x, rfl⟩ := T.cls_surjective ξ
  funext n o
  change _ = (C.lattices h nested).action.far (T.cls fun q => copy ε (fun l => (τ q).mul (F.v t q.1 l)) i (x q) n o)
  simp only [copies, copy, LinearMap.comp_apply, LinearMap.single_apply]
  obtain rfl | ne := eq_or_ne n (ε i).1
  · simp only [Pi.single_eq_same, LinearMap.pi_apply, LinearMap.comp_apply]; exact congrArg _ (congrArg _ e)
  · simp only [Pi.single_eq_of_ne ne]; exact ((congrArg _ (map_zero T.cls)).trans (map_zero _)).symm
end Realises
end FormsAsCovers.Summit.Robustness.Bridge
