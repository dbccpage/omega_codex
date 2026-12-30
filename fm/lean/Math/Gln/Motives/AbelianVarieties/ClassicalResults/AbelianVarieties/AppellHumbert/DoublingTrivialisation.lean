import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Real Classical Topology

namespace Trivial

variable {g : ℕ} {X : AV g} {𝓛 : X.A.Modules}

def dbl (j : pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ pb (negMor X.f X.L) 𝓛) (x : CPt X.A) (ε ε' : SectionEvaluation₂ 𝓛) : SectionEvaluation₂ 𝓛 :=
  pushEv (X.L.schemeNsmul 2) (homEv j.hom (tensorEv x (powEv x ε 3) (pullEv (negMor X.f X.L) x ε')))

theorem dbl_smul (h2 : StPull) (h3 : StTensor) (h4 : StUnif) (u : Unif X) (hL : IsInvertible 𝓛)
    (j : pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ pb (negMor X.f X.L) 𝓛) {v : E g} {ε ε' : SectionEvaluation₂ 𝓛}
    (hε : IsEv (u.e v) 𝓛 ε) (hε' : IsEv (u.e (-v)) 𝓛 ε') {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    dbl j (u.e v) (c • ε) (c' • ε') = (c ^ 3 * c') • dbl j (u.e v) ε ε' := by
  rw [← h4.neg u v] at hε'
  have hp := h3.pow 3 hL hε
  have hq := h2.pull (negMor X.f X.L) hL hε'
  have ht := h3.tensor (hL.tensorPow_monoidalV2 3) (hL.pullback (negMor X.f X.L)) hp.1 hq.1
  have h := ht.2.2 _ _ (pow_ne_zero 3 hc) hc'
  rw [dbl, dbl, hp.2.2 c hc, hq.2.2 c' hc', h]
  rfl

theorem dbl_triv (h1 : StLine) (h2 : StPull) (h3 : StTensor) (h4 : StUnif) (u : Unif X) (hL : IsInvertible 𝓛)
    (j : pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ pb (negMor X.f X.L) 𝓛) {D : Set (E g)} (hD : IsOpen D)
    {τ τ' : E g → SectionEvaluation₂ 𝓛} (hτ : TrivOn D u.e 𝓛 τ) (hτ' : TrivOn D (fun v => u.e (-v)) 𝓛 τ') :
    TrivOn D (fun v => u.e (2 • v)) 𝓛 fun v => dbl j (u.e v) (τ v) (τ' v) := by
  have e1 : (fun v => u.e (-v)) = fun v => u.e v ≫ negMor X.f X.L := funext fun v => (h4.neg u v).symm
  have e2 : (fun v => u.e (2 • v)) = fun v => u.e v ≫ X.L.schemeNsmul 2 := funext fun v => (h4.nsmul u 2 v).symm
  rw [e1] at hτ'
  rw [e2]
  have hh : Hol u.e := u.hol
  exact h2.triv_push (X.L.schemeNsmul 2) hL (h1.triv_iso j (h3.triv_tensor (hL.tensorPow_monoidalV2 3)
    (hL.pullback (negMor X.f X.L)) hD hh (h3.triv_pow 3 hL hD hh hτ) (h2.triv_pull (negMor X.f X.L) hL hD hh hτ')))

theorem triv_mono {A : Scheme.{0}} {𝓜 : A.Modules} {D D' : Set (E g)} {e : E g → CPt A} {τ : E g → SectionEvaluation₂ 𝓜}
    (h : TrivOn D e 𝓜 τ) (hD : D' ⊆ D) : TrivOn D' e 𝓜 τ :=
  ⟨fun v hv => h.isEv v (hD hv), fun U s => (h.diff U s).mono (Set.inter_subset_inter_left _ hD)⟩

theorem exists_triv (h1 : StLine) (h2 : StPull) (h3 : StTensor) (h4 : StUnif) (a4 : StGlobal) (u : Unif X)
    (hL : IsInvertible 𝓛) (j : pb (X.L.schemeNsmul 2) 𝓛 ≅ 𝓛.tensorPow 3 ⊗ pb (negMor X.f X.L) 𝓛) :
    ∃ (τ : E g → SectionEvaluation₂ 𝓛) (p : E g → ℂ), TrivOn Set.univ u.e 𝓛 τ ∧ Quad p ∧
      ∀ v, τ (2 • v) = exp (p v) • dbl j (u.e v) (τ v) (τ (-v)) := by
  have hh : Hol u.e := u.hol
  choose U s hs hU using fun i : E g => h1.exists_frame (u.e i) hL
  have hex : ∀ i v : E g, ∃ ε : SectionEvaluation₂ 𝓛, In (u.e v) (U i) → IsEv (u.e v) 𝓛 ε ∧ ε (U i) (s i) = 1 := by
    intro i v
    by_cases h : In (u.e v) (U i)
    · obtain ⟨ε, hε⟩ := h1.exists_ev (hs i) h
      exact ⟨ε, fun _ => hε⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ε hε using hex
  obtain ⟨W, hW⟩ : ∃ W : E g → Set (E g), ∀ i, W i = {v | In (u.e v) (U i)} := ⟨_, fun _ => rfl⟩
  have hm : ∀ {i v}, v ∈ W i → In (u.e v) (U i) := fun {i v} h => by rw [hW] at h; exact h
  have hself : ∀ v, v ∈ W v := fun v => by rw [hW]; exact hU v
  have hWo : ∀ i, IsOpen (W i) := fun i => by rw [hW]; exact (hh (U i) 0).1
  have hev : ∀ {i v}, v ∈ W i → IsEv (u.e v) 𝓛 (ε i v) := fun h => (hε _ _ (hm h)).1
  have hone : ∀ {i v}, v ∈ W i → ε i v (U i) (s i) = 1 := fun h => (hε _ _ (hm h)).2
  have hkey : ∀ {i v} {η : SectionEvaluation₂ 𝓛}, v ∈ W i → IsEv (u.e v) 𝓛 η → η = η (U i) (s i) • ε i v := by
    intro i v η h hη
    have := h1.eq_smul (hs i) (hm h) (hev h) hη
    rwa [hone h, div_one] at this
  have hne : ∀ {i v} {η : SectionEvaluation₂ 𝓛}, v ∈ W i → IsEv (u.e v) 𝓛 η → η (U i) (s i) ≠ 0 :=
    fun h hη => h1.frame_ne (hs _) (hm h) hη
  have htr : ∀ i, TrivOn (W i) u.e 𝓛 (ε i) := by
    intro i
    refine h1.triv_of (hWo i) hh (fun v hv => hev hv) fun v hv => ⟨U i, s i, hs i, hm hv, ?_⟩
    refine (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(hWo i).mem_nhds hv] with w hw using hone hw
  have hd : ∀ k l, TrivOn (W k ∩ (fun v => -v) ⁻¹' W l) (fun v => u.e (2 • v)) 𝓛
      fun v => dbl j (u.e v) (ε k v) (ε l (-v)) := by
    intro k l
    exact dbl_triv h1 h2 h3 h4 u hL j ((hWo k).inter ((hWo l).preimage continuous_neg))
      (triv_mono (htr k) Set.inter_subset_left)
      (triv_mono (h1.triv_comp (a := fun v => -v) (htr l) differentiable_id.neg) Set.inter_subset_right)
  have hdev : ∀ {k l v}, v ∈ W k → -v ∈ W l → IsEv (u.e (2 • v)) 𝓛 (dbl j (u.e v) (ε k v) (ε l (-v))) :=
    fun hk hl => (hd _ _).isEv _ ⟨hk, hl⟩
  obtain ⟨t, p, hp, htd, htn, htγ, ht2⟩ := a4 g (E g) W (fun i k v => ε i v (U k) (s k))
    (fun i k l v => dbl j (u.e v) (ε k v) (ε l (-v)) (U i) (s i)) hWo (fun v => ⟨v, hself v⟩)
    (fun i k => ((htr i).diff (U k) (s k)).mono fun v hv => ⟨hv.1, hm hv.2⟩)
    (fun i v hv => hone hv)
    (fun i k l v hi hk _ => (congrFun (congrFun (hkey hk (hev hi)) (U l)) (s l)).symm)
    (fun i k l => ((hd k l).diff (U i) (s i)).mono fun v hv => ⟨⟨hv.2.1, hv.2.2⟩, hm hv.1⟩)
    (fun i k l v hi hk hl => hne hi (hdev hk hl))
    (by
      intro i k l i' k' l' v hi hk hl _ hk' hl'
      have a := dbl_smul h2 h3 h4 u hL j (hev hk') (hev hl') (hne hk' (hev hk)) (hne hl' (hev hl))
      rw [← hkey hk' (hev hk), ← hkey hl' (hev hl)] at a
      have b := congrFun (congrFun (a.symm.trans (hkey hi (hdev hk hl))) (U i')) (s i')
      simp only [Pi.smul_apply, smul_eq_mul] at b
      linear_combination b)
  have hτ : ∀ {i v}, v ∈ W i → t v v • ε v v = t i v • ε i v := by
    intro i v hi
    rw [htγ v i v (hself v) hi, mul_comm, mul_smul, ← hkey hi (hev (hself v))]
  refine ⟨fun v => t v v • ε v v, p, ?_, hp, fun v => ?_⟩
  · refine h1.triv_of isOpen_univ hh (fun v _ => h1.smul (hev (hself v)) (htn v v (hself v)))
      fun v _ => ⟨U v, s v, hs v, hU v, ?_⟩
    refine ((htd v).differentiableAt ((hWo v).mem_nhds (hself v))).congr_of_eventuallyEq ?_
    filter_upwards [(hWo v).mem_nhds (hself v)] with w hw
    rw [hτ hw]
    simp only [Pi.smul_apply, smul_eq_mul, hone hw, mul_one]
  · have a := dbl_smul h2 h3 h4 u hL j (hev (hself v)) (hev (hself (-v))) (htn _ _ (hself v)) (htn _ _ (hself (-v)))
    have b := hkey (hself (2 • v)) (hdev (hself v) (hself (-v)))
    have c := ht2 _ _ _ v (hself (2 • v)) (hself v) (hself (-v))
    beta_reduce at c ⊢
    rw [a, c]
    generalize dbl j (u.e v) (ε v v) (ε (-v) (-v)) (U (2 • v)) (s (2 • v)) = z at b ⊢
    rw [b, smul_smul, smul_smul]
    congr 1
    ring

theorem lat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]
  congr 1
  funext i
  simp

theorem lat_neg (Ω : Period g) (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a := by
  rw [lat, lat, ← map_neg]
  congr 1
  funext i
  simp

end Trivial

open Trivial in
theorem trivial_ (h1 : StLine) (h2 : StPull) (h3 : StTensor) (h4 : StUnif) (h5 : StCube) (a4 : StGlobal) : StTrivial := by
  intro g X u 𝓛 hL
  obtain ⟨j⟩ := h5 g X 𝓛 hL
  obtain ⟨τ, p, hτ, hp, h2τ⟩ := exists_triv h1 h2 h3 h4 a4 u hL j
  have hh : Hol u.e := u.hol
  have hper : ∀ a v, u.e (v + lat u.Ω a) = u.e v := fun a v =>
    congrArg Subtype.val ((u.eq_iff _ _).2 ⟨a, rfl⟩)
  have hsh : ∀ a, TrivOn Set.univ u.e 𝓛 fun v => τ (v + lat u.Ω a) := by
    intro a
    have := h1.triv_comp (a := fun v => v + lat u.Ω a) hτ (differentiable_id.add_const _)
    have e1 : (u.e ∘ fun v => v + lat u.Ω a) = u.e := funext (hper a)
    rw [e1] at this
    exact this
  choose e hed he using fun a => h1.ratio hL isOpen_univ hh hτ (hsh a)
  have hne : ∀ a v, e a v ≠ 0 := fun a v => (he a v trivial).1
  have hs : ∀ a v, τ (v + lat u.Ω a) = e a v • τ v := fun a v => (he a v trivial).2
  have hev : ∀ v, IsEv (u.e v) 𝓛 (τ v) := fun v => hτ.isEv v trivial
  have hcan : ∀ v (c c' : ℂ), c • τ v = c' • τ v → c = c' := fun v c c' h => smul_left_injective ℂ (hev v).ne h
  refine ⟨τ, e, p, hτ, ⟨fun a => differentiableOn_univ.1 (hed a), hne, fun a b v => ?_⟩, hp, fun a v => ?_, hs⟩
  · apply hcan v
    rw [mul_smul, ← hs, ← hs, ← hs, lat_add, add_assoc, add_comm (lat u.Ω a)]
  · apply hcan (2 • v)
    have e1 : 2 • v + lat u.Ω (2 • a) = 2 • (v + lat u.Ω a) := by
      rw [two_smul ℕ a, lat_add, smul_add, two_smul ℕ (lat u.Ω a)]
    have e2 : -(v + lat u.Ω a) = -v + lat u.Ω (-a) := by rw [lat_neg, neg_add]
    rw [← hs, e1, h2τ, h2τ v, e2, hs, hs, hper, dbl_smul h2 h3 h4 u hL j (hev v) (hev (-v)) (hne _ _) (hne _ _),
      smul_smul, smul_smul, exp_sub]
    congr 1
    field_simp

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
