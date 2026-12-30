import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LeadingTerms

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L F : Lin} [Tensor L] [ValuedField L] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {c : SitedFieldEmbedding L F}

theorem excess_map_snd_eq_sub (Y : F.Sub κ) (X : F.Sub (ι ⊕ κ)) : exc Y (X.map .snd) = exc (.prod ⊤ Y) X - exc (.prod ⊤ ⊥) X := by
  have e (Y : F.Sub κ) : .prod ⊤ Y ⊔ X = .prod ⊤ (Y ⊔ X.map .snd) := by
    refine le_antisymm (sup_le (by gcongr; simp) fun v m => mem_prod.2 ⟨by simp, le_sup_right (a := Y) (mem_map.2 ⟨v, m, by simp⟩)⟩) fun v m => ?_
    obtain ⟨a, p, _, k, e⟩ := mem_sup.1 (mem_prod.1 m).2
    obtain ⟨b, q, rfl⟩ := mem_map.1 k
    refine mem_sup.2 ⟨v - b, mem_prod.2 ⟨by simp, ?_⟩, b, q, by simp⟩
    convert p using 1; rw [eq_sub_of_add_eq e]; ext; simp
  simp [exc, e]

variable (c) in
structure ValuedPoint where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  e : SitedFieldEmbedding L Ω
  d : ℝ
  scales : IsScalingEmbedding e d
  x : Galois.Point F Ω
  const : x.Over c e

attribute [instance] ValuedPoint.tensor ValuedPoint.valued

variable (c) in
abbrev rescaled (t : ℝ) (A : F.Sub (ι ⊕ κ)) : F.Sub (ι ⊕ κ) := (c.onMap ((scalarMap t).prod 1)).preimage A

theorem surjective_rescale (t : ℝ) : Function.Surjective ((scalarMap t).prod 1 : L.Map (ι ⊕ κ) (ι ⊕ κ)) := fun v => by
  obtain ⟨u, e⟩ := (scalarMap_bijective t).2 fun i => v (.inl i)
  exact ⟨Sum.elim u fun i => v (.inr i), by ext (i | i) <;> simp [e]⟩

variable (c) in
structure AllLattices (𝓡 : ∀ {ι : Type} [Finite ι], F.Sub ι → Prop) : Prop where
  prod {ι κ : Type} [Finite ι] [Finite κ] {A : F.Sub ι} (C : L.Sub κ) : 𝓡 A → 𝓡 (A.prod (c C))
  preimage {ι κ : Type} [Finite ι] [Finite κ] {A} {a : L.Map ι κ} : Function.Surjective a → 𝓡 A → 𝓡 ((c.onMap a).preimage A)

namespace ValuedPoint
variable (z z' : ValuedPoint c)

def IsGeneric : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X Y : F.Sub ι), rk (X ⊔ Y) ≤ rk (z.x X ⊔ z.x Y)

def Agree (A : F.Sub ι) : Prop := ∀ Y, exc (red (z.e Y)) (red (z.x A)) = exc (red (z'.e Y)) (red (z'.x A))

theorem red_rescaled (t : ℝ) (A : F.Sub (ι ⊕ κ)) :
    (red (z.x (rescaled c (-t) A))).map .snd = lead (t / z.d) ((sub (z.x A)).relImage (ball 0)) := by
  have s : Function.Surjective (z.e.onMap ((scalarMap (-t)).prod 1 : L.Map (ι ⊕ κ) (ι ⊕ κ))) := by
    have := surjective_rescale (L := L) (ι := ι) (κ := κ) (-t)
    rw [Lin.Map.surjective_iff] at this ⊢
    simpa only [Hom.map_image, Lax.map_top] using congrArg (fun X => z.e X) this
  have b : (sub (z.e (scalarRel (-t)))).relImage (ball 0) = (ball (-t / z.d) : z.Ω.Mod ι) := by
    rw [← z.scales.mod_relImage, ← twist_eq_relImage]; simp
  have e : lead (t / z.d) ((sub (z.x A)).relImage (ball 0)) = fib ((sub (z.x A)).relImage (ball (-t / z.d))) := by
    rw [← neg_neg (t / _), ← fib_twist]; simp [neg_div]
  rw [rescaled, z.x.map_preimage (by rw [← Hom.map_graph, ← Hom.map_graph]; exact z.const.eq _) _ s, ← fib_lat, ← fib_map _ (lat_le_ball _),
    IsScalingEmbedding.lat_map_snd, fib_inf_ball, e, ← b, ← graph_scalarMap]
  congr 1; ext y
  simp only [Hom.map_graph, Hom.map_preimage, mem_relImage, Lin.Sub.Rel, Lin.Map.mem_preimage]
  simp [Lin.Map.mem_graph]

variable {z z'}

theorem isClosed_agree : IsClosed {A : F.Sub ι | Agree z z' A} := by
  simp only [Agree, Set.ofPred_forall]
  have h (z : ValuedPoint c) : Continuous fun A : F.Sub ι => red (z.x A) := red.continuous.comp z.x.continuous
  exact isClosed_iInter fun Y => isClosed_eq (continuous_excess₃ continuous_const (h z)) (continuous_excess₃ continuous_const (h z'))

theorem Agree.map_snd {A : F.Sub (ι ⊕ κ)} (h : Agree z z' A) (Y) :
    exc (red (z.e Y)) ((red (z.x A)).map .snd) = exc (red (z'.e Y)) ((red (z'.x A)).map .snd) := by
  have a := h (.prod ⊤ Y); have b := h (.prod ⊤ ⊥)
  simp only [Lax.map_prod, Lax.map_top, Lax.map_bot] at a b
  rw [excess_map_snd_eq_sub, excess_map_snd_eq_sub, a, b]

theorem Agree.of_lead {l : Filter ℝ} [l.NeBot] {A : F.Sub (ι ⊕ κ)} {B} (h : ∀ t, Agree z z' (rescaled c t A))
    (a : Tendsto (fun t => lead (t / z.d) ((sub (z.x A)).relImage (ball 0))) l (𝓝 (red (z.x B))))
    (b : Tendsto (fun t => lead (t / z'.d) ((sub (z'.x A)).relImage (ball 0))) l (𝓝 (red (z'.x B)))) : Agree z z' B := fun Y =>
  tendsto_nhds_unique (((continuous_excess₃ continuous_const continuous_id).tendsto _).comp a) <|
    (((continuous_excess₃ continuous_const continuous_id).tendsto _).comp b).congr fun t => by
      dsimp; rw [← red_rescaled, ← red_rescaled, (h _).map_snd]

theorem IsGeneric.tendsto_image (g : z.IsGeneric) (A : F.Sub (ι ⊕ κ)) :
    Tendsto (fun t => lead (t / z.d) ((sub (z.x A)).relImage (ball 0))) atTop (𝓝 (red (z.x (A.map .snd)))) := by
  rw [show z.x (A.map .snd) = (z.x A).map .snd from (z.x.toSitedFieldEmbedding g).map_map ..]
  simpa [Function.comp_def, relImage_top] using (tendsto_lead_red ((sub (z.x A)).relImage (ball 0))).comp (tendsto_id.atTop_div_const z.scales.pos)

theorem IsGeneric.tendsto_kernel (g : z.IsGeneric) (A : F.Sub (ι ⊕ κ)) :
    Tendsto (fun t => lead (t / z.d) ((sub (z.x A)).relImage (ball 0))) atBot (𝓝 (red (z.x (A.comap .inr)))) := by
  have e : z.x (A.comap .inr) = core ((sub (z.x A)).relImage (ball 0)) := ((z.x.toSitedFieldEmbedding g).map_comap ..).trans (by simp [relImage_bot]; rfl)
  rw [e, tendsto_iff_dist_tendsto_zero]
  generalize (sub (z.x A)).relImage (ball 0) = M
  refine (tendsto_sub_nhds_zero_iff.2 ((tendsto_lead_atBot M).comp (tendsto_id.atBot_div_const z.scales.pos))).congr fun t => ?_
  rw [dist_comm, dist_of_le (red_core_le_lead (t / z.d) M), red.rk_eq]; rfl

variable {𝓡 : ∀ {ι : Type} [Finite ι], F.Sub ι → Prop} (l : AllLattices c @𝓡) (h : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, 𝓡 A → Agree z z' A)
  {A : F.Sub ι} (r : 𝓡 A)
include l h r

omit h in
theorem _root_.SteinbergRankThree.Gauss.AllLattices.comap {f : Mat κ ι} (s : ∀ v : ι → L.M, ∃ u, f.app u = v) : 𝓡 (A.comap f) := by
  simpa using l.preimage (a := .ofMat f) s r

theorem test_eq (f : Mat ι κ) {t : ℝ} (p : 0 < t) : test (t / z.d) f (z.x A) = test (t / z'.d) f (z'.x A) := by
  let m : Mat (ι ⊕ κ) (ι ⊕ κ) := .pair .fst (f.comp .fst - .snd)
  have s {L : Lin} (v : ι ⊕ κ → L.M) : ∃ u, m.app u = v := ⟨m.app v, by ext (i | i) <;> simp [m]⟩
  have k (z : ValuedPoint c) (u : ℝ) : lead (u * (t / z.d)) ((lat (z.x A)).map f) =
      (red (z.x (rescaled c (-(u * t)) ((A.prod (c ⊥)).comap m)))).map .snd := by
    have := z.x.map_preimage (f := .ofMat m) (f' := .ofMat m) (by simpa using z.const.eq (Lin.Map.ofMat m).graph) (A.prod ⊥) s
    simp only [Lin.Map.preimage_ofMat] at this
    rw [red_rescaled, mul_div_assoc, c.map_bot, this]; congr 1; ext y
    simp [m, Lin.Sub.Rel, lat, sub_eq_zero, funext_iff, and_assoc, and_left_comm]
  rw [test_eq_integral _ _ (div_pos p z.scales.pos), test_eq_integral _ _ (div_pos p z'.scales.pos)]
  congr 1; ext u
  simpa [k, exc, rescaled] using (h (l.preimage (surjective_rescale (-(u * t))) (l.comap (l.prod ⊥ r) s))).map_snd ⊤

theorem rk_map_eq (f : Mat ι κ) : rk ((z.x A).map f) = rk ((z'.x A).map f) :=
  tendsto_nhds_unique_of_eventuallyEq ((tendsto_test_atTop ..).comp (tendsto_id.atTop_div_const z.scales.pos))
    ((tendsto_test_atTop ..).comp (tendsto_id.atTop_div_const z'.scales.pos)) ((eventually_gt_atTop 0).mono fun _ => test_eq l h r f)

theorem rk_inf_eq (C : L.Sub ι) : rk (z.x A ⊓ z.e C) = rk (z'.x A ⊓ z'.e C) := by
  have := rk_map_eq l h (l.prod C r) (.fst + .snd)
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map, z.const.eq, z'.const.eq] at this
  linarith [rk_sup_add_inf (z.x A) (z.e C), rk_sup_add_inf (z'.x A) (z'.e C), z.x.rk_eq A, z'.x.rk_eq A, z.e.rk_eq C, z'.e.rk_eq C]

theorem agree_relImage (g : z.IsGeneric) (g' : z'.IsGeneric) (R : L.Sub (ι ⊕ κ)) : Agree z z' ((c R).relImage A) := by
  have k {ι : Type} [Finite ι] {A : F.Sub ι} (r : 𝓡 A) (C) : Agree z z' (A ⊓ c C) := by
    have r := l.comap (l.prod C r) (f := .pair .snd (.fst + .snd)) fun v =>
      ⟨Sum.elim (fun i => v (.inr i) - v (.inl i)) fun i => v (.inl i), by ext (i | i) <;> simp⟩
    convert Agree.of_lead (fun t => h (l.preimage (surjective_rescale t) r)) (g.tendsto_kernel _) (g'.tendsto_kernel _)
    ext; simp
  refine .of_lead (fun t => ?_) (g.tendsto_image _) (g'.tendsto_image _)
  rw [rescaled, Lin.Map.preimage_inf, ← Hom.map_preimage]
  exact k (l.preimage (surjective_rescale t) (l.comap r fun v => ⟨Sum.elim v 0, by simp⟩)) _

end ValuedPoint
end SteinbergRankThree.Gauss
