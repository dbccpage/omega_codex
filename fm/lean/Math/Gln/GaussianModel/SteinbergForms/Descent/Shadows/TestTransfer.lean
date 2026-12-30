import Gln.GaussianModel.SteinbergForms.Descent.Shadows.NearlyNaturalTests

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset Real Kernel

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I Λ : Type} [DecidableEq I] {J S₀ : Finset I}

abbrev Datum.image (D : Datum Ω I Λ) (φ : GaussianFoundations.Hom Ω Ω') (σ : Set Site → Set Site) : Datum Ω' I Λ :=
  ⟨D.K.map φ, fun k => (D.s k).map φ, D.v, fun k => σ (D.Q k), σ D.Z, D.ε⟩

namespace Nice
variable (φ : GaussianFoundations.Hom Ω Ω') (K : Kernel Ω I Λ) (T : Test Ω I) (G : Cx Ω (Finset I))

theorem act_map : (T.map φ).act (G.map φ) = (T.act G).map φ := by unfold Test.act Cx.map; congr 1; simp

theorem twist_map (j) : (K.map φ).twist j = (K.twist j).map φ := by unfold Kernel.twist Test.map; congr 1; simp [within]

theorem cone_map (s : Form Ω Λ) (C) : (K.map φ).cone (s.map φ) C = (K.cone s C).map φ := by
  have e : φ ((K.sub.tens s.sub).prod K.sub) = ((φ K.sub).tens (φ s.sub)).prod (φ K.sub) := by simp [tens]
  have k (K : Kernel Ω' I Λ) (X) (e : K.sub = X) :
      K = { K with sub := X, d_mem := e ▸ K.d_mem, graded := e ▸ K.graded, move_mem := e ▸ K.move_mem, box_mem := e ▸ K.box_mem } := by subst e; rfl
  exact k ((K.map φ).cone (s.map φ) C) _ e.symm

theorem test_map (s : I → Form Ω Λ) (l) : (K.map φ).test (fun k => (s k).map φ) l = (K.test s l).map φ := by
  induction l with
  | nil => rfl
  | cons k l h => rw [test_cons, test_cons, h]; exact cone_map ..

theorem h_image (D : Datum Ω I Λ) (e : Emb Ω Ω') (σ j n) : (D.image e.toHom σ).h J j S₀ n (G.map e.toHom) = D.h J j S₀ n G := by
  rw [Datum.h, Datum.test, test_map, h_value, twist_map, act_map, Cx.h_map]; rfl

theorem h_act_cut {X : Ω.Sub Unit} (t : Indep T.sub X) (i : ∀ n S, Indep (G.sub n S) X) (n S) : (T.act (G.cut X)).h n S = (T.act G).h n S * rk X := by
  have e : T.act (G.cut X) = (T.act G).cut X := by unfold Test.act Cx.cut; congr 1; ext; simp; aesop
  have i : (T.act G).In fun _ => Apart X := T.oper.isIn_act (fun _ => t) fun _ _ _ => i _ _
  rw [e]; generalize T.act G = E at i
  rw [Cx.h, Cx.h, ← excess_inf_pow₃ (i.cycles n S) (i.bounds n S)]; congr 1
  exacts [inf_right_comm .., map_inf_pow (i _ _) _]

end Nice

namespace Datum.Nice
variable [Fintype I] {D : Datum Ω I I} {C : CoinSiteAssignment Ω I} {w : Weight I} {θ : ℝ} {m : ℕ} (h : D.Nice C w θ J S₀ m)
include h

theorem map (e : SitedFieldEmbedding Ω Ω') : (D.image e.toHom id).Nice (C.map e) w θ J S₀ m := by
  obtain ⟨s, o, v, T, n, t⟩ := h
  exact ⟨⟨s.coins, s.countable, e.on s.on_kernel, fun k m => let ⟨g, h⟩ := s.form k m; ⟨e g, congrArg (·.map e.toHom) h⟩, fun k m => (e.rk_eq _).trans (s.rk_eq k m),
    fun k m => (s.generic k m).map e, s.apart, s.subset, fun k m => e.on (s.off k m), s.pairwise⟩, o.map _, v, T, ⟨n.lt, n.vol, n.small, n.near.map e.toEmb⟩, t⟩

theorem copy (σ : Equiv.Perm Site) : (D.image (perm σ).toHom (σ '' ·)).Nice (C.copy σ) w θ J S₀ m := by
  obtain ⟨s, o, v, T, n, t⟩ := h
  have d {A B} := (Set.disjoint_image_iff (s := A) (t := B) σ.injective).2
  exact ⟨⟨s.coins, s.countable.image _, On.image s.on_kernel σ, fun k m => let ⟨g, h⟩ := s.form k m; ⟨perm σ g, congrArg (·.map (perm σ).toHom) h⟩,
    fun k m => ((perm σ).rk_eq _).trans (s.rk_eq k m), fun k m => (s.generic k m).copy σ, fun k m => (d (s.apart k m)).mono_right (Set.image_union ..).ge,
    fun k m => Set.image_mono (s.subset k m), fun k m => On.mono (On.image (s.off k m) σ) (σ.image_compl _).le, fun _ a _ b n => d (s.pairwise a b n)⟩,
    o.map _, v, T, ⟨n.lt, n.vol, n.small, n.near.map _⟩, t⟩

theorem congr {C' : CoinSiteAssignment Ω I} (a : C.Agree C' J) : D.Nice C' w θ J S₀ m := by
  obtain ⟨s, o, t⟩ := h
  exact ⟨{ s with
    rk_eq := a.1 ▸ s.rk_eq
    generic k m := by simpa only [a.2 k m] using s.generic k m
    apart k m := by simpa only [a.2 k m] using s.apart k m }, o, by simpa only [CoinSiteAssignment.table, CoinSiteAssignment.unit, a.1] using t⟩

end Datum.Nice

theorem Nice.test_mem {K : Kernel Ω I Λ} {s : I → Form Ω Λ} {P : Class Ω} (k : P K.sub) : ∀ l : List I, (∀ k ∈ l, P (s k).sub) → P (K.test s l).sub
  | [], _ => k
  | _ :: l, h => have := test_mem k l fun k m => h k (.tail _ m); P.prod (P.tens this (h _ (.head _))) this

theorem Nice.on_test [DecidableEq Λ] {D : Datum Ω I Λ} {C : CoinSiteAssignment Ω I} {line} (s : D.Sound C line J) (j) :
    On (D.Z ∪ ⋃ k ∈ J, C.sites k) ((D.test J).twist j).sub := by
  refine (On _).inf (test_mem (On.inl s.on_kernel) _ fun k m => ?_) ((On _).comap (On _).bot)
  rw [mem_toList] at m
  exact On.mono (s.generic k m).on_sites (Set.union_subset (fun _ h => .inr (Set.mem_biUnion m h)) ((s.subset k m).trans Set.subset_union_left))

end SteinbergForms.Descent.Shadow
