import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.DirectIntegral
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Exchangeability
import Gln.Reciprocity.FontaineMazur.Ground.Product.Projection
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

variable {Λ : DepthSpace} {G : Ground Λ} {u : Set (ℕ ⊕ ℕ)} {s s' e : ℕ} {S T T' : G.Sub} {f g : ℕ ↪ ℕ}

variable (G) in
def atSample (s : ℕ) : Embedding G.toBundle G.toBundle := G.copy (.inl s : ℕ ⊕ ℕ)

variable (G) in
def move (f g : ℕ ↪ ℕ) : Embedding G.toBundle G.toBundle := G.relabel (f.sumMap g)

theorem read_apply {X : Type*} [MeasurableSpace X] {μ : Measure X} (γ : Grading G.Sub μ) (f : BoundedLatticeHom G.Sub G.Sub)
    (h : ∀ S, val (f S) = val S) (A : Set X) : γ.read f h A = f (γ A) := rfl

theorem place_left_eq : (place G s e).sub (G.tensor.left S) = (atSample G s).sub S := G.copy₂_left ..

theorem on_atSample (h : .inl s ∈ u) : G.IsSupportedOnFactors u ((atSample G s).sub S) := G.on_copy h _

theorem on_placed (hs : .inl s ∈ u) (he : .inr e ∈ u) : G.IsSupportedOnFactors u ((place G s e).sub S) := (G.embOn_copy₂ _ hs he).sub _

theorem move_place : (move G f g).sub ((place G s e).sub S) = (place G (f s) (g e)).sub S := Ground.relabel_copy₂ ..

theorem move_atSample : (move G f g).sub ((atSample G s).sub S) = (atSample G (f s)).sub S := Ground.relabel_copy ..

theorem val_move_inf {f' : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ f' n) (hS : G.IsSupportedOnFactors (univ : Set (ℕ ⊕ ℕ)) S) (hT : G.IsSupportedOnFactors (univ : Set (ℕ ⊕ ℕ)) T) :
    val ((move G f IndexRelabelling.even).sub S ⊓ (move G f' IndexRelabelling.odd).sub T) = val S * val T := by
  refine ((hS.relabel _).val_inf ((hT.relabel _).mono ?_)).trans (by simp)
  rintro _ ⟨i | i, -, rfl⟩ ⟨j | j, -, h⟩ <;> simp [ne] at h
  omega

variable (G) in
theorem exists_halves : ∃ e : Embedding G.toBundle G.toBundle, ∀ S, G.IsSupportedOnFactors (univ : Set (ℕ ⊕ ℕ)) S →
    e.sub ((move G IndexRelabelling.even IndexRelabelling.even).sub S) = G.tensor.left S ∧ e.sub ((move G IndexRelabelling.odd IndexRelabelling.odd).sub S) = G.tensor.right S := by
  have inj : Function.Injective fun x : (ℕ ⊕ ℕ) × ℕ => IndexRelabelling.factor x.1 x.2 := fun _ _ h => Prod.ext_iff.2 (IndexRelabelling.factor_inj.1 h)
  obtain ⟨f, hf, -⟩ := IndexRelabelling.exists_glue
    ((inj.comp ((IndexRelabelling.even.sumMap IndexRelabelling.even).injective.prodMap Function.injective_id)).sumElim
      (inj.comp ((IndexRelabelling.odd.sumMap IndexRelabelling.odd).injective.prodMap Function.injective_id))
      (by rintro ⟨i | i, m⟩ ⟨j | j, n⟩ <;> simp <;> omega))
    ((IndexRelabelling.even.injective.comp inj).sumElim (IndexRelabelling.odd.injective.comp inj) (by intro _ _; simp; omega))
    ((IndexRelabelling.spare (ℕ ⊕ ℕ) true).trans IndexRelabelling.even) (by rintro (x | x) n <;> simp; omega)
  refine ⟨G.rename f, fun S h => ?_⟩
  simp only [move, Ground.relabel, G.rename_rename_sub, G.left_eq, G.right_eq]
  constructor <;> refine h.rename_congr ?_ <;> rintro _ ⟨i, -, m, rfl⟩ <;> rw [Function.Embedding.trans_apply, IndexRelabelling.relabel_factor]
  exacts [hf (.inl (i, m)), hf (.inr (i, m))]

def IsRight (T : G.Sub) : Prop := ∀ s s' e, (place G s e).sub T = (place G s' e).sub T

theorem isRight_right (T : G.Sub) : IsRight (G.tensor.right T) := fun _ _ _ => by simp [place]

theorem isClosed_isRight : IsClosed {T : G.Sub | IsRight T} := by
  simp only [IsRight, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

theorem IsRight.on (h : IsRight T) (he : .inr e ∈ u) : G.IsSupportedOnFactors u ((place G s e).sub T) := by
  have on (r) : G.IsSupportedOnFactors {Sum.inl r, Sum.inr e} ((place G s e).sub T) := h r s e ▸ on_placed (by simp) (by simp)
  refine ((on 0).inter (on 1)).mono ?_
  rintro _ ⟨rfl | rfl, h⟩
  · simp at h
  · exact he

theorem exists_isRight (h : G.IsSupportedOnFactors {(.inr 0 : ℕ ⊕ ℕ)} S) : ∃ T, IsRight T ∧ (place G 0 0).sub T = S := by
  obtain ⟨f, hf, -⟩ := IndexRelabelling.exists_glue (IndexRelabelling.factor (.inr 0 : ℕ ⊕ ℕ)).injective IndexRelabelling.odd.injective IndexRelabelling.even
    (by intro _ _; simp; omega)
  refine ⟨(G.rename f).sub S, fun s s' e => ?_, ?_⟩ <;> simp only [place, Ground.copy₂, G.rename_rename_sub]
  · refine h.rename_congr ?_
    rintro _ ⟨_, rfl, m, rfl⟩; simp [hf]
  · refine h _ ?_
    rintro _ rfl; ext m; simp [hf]

theorem IsRight.val_inf (h : IsRight T) (S : G.Sub) : val (G.tensor.left S ⊓ T) = val S * val T := by
  rw [← (place G 0 0).val_sub, map_inf, place_left_eq, (on_atSample (mem_singleton _)).val_inf (h.on (by simp))]; simp

theorem IsRight.dist_inf (h : IsRight T) (h' : IsRight T') (S : G.Sub) :
    dist (G.tensor.left S ⊓ T) (G.tensor.left S ⊓ T') = val S * dist T T' := by
  rw [← (place G 0 0).dist_sub, map_inf, map_inf, place_left_eq,
    dist_inf_inf_of_on (on_atSample (mem_singleton _)) (h.on (by simp)) (h'.on (by simp))]; simp

open RealFiltration in
open scoped RealInnerProductSpace in
theorem exists_near_product {Z U : G.Sub} {c : ℝ} (le : U ≤ G.tensor.left Z)
    (lt : 2 * (val Z * val U - val ((place G 0 0).sub U ⊓ (place G 1 0).sub U)) < val Z * c) :
    ∃ T, IsRight T ∧ dist (G.tensor.left Z ⊓ T) U ≤ c := by
  by_contra! far
  set y := G.proj {(.inr 0 : ℕ ⊕ ℕ)} (.indicator ((place G 0 0).sub U)) with hy
  have bound (S : G.Sub) : G.proj {(.inr 0 : ℕ ⊕ ℕ)} (.indicator ((place G 0 0).sub (G.tensor.left S))) = const (val S) := by
    rw [place_left_eq, (on_atSample (by simp)).indicator.proj_eq_const, mean_indicator, Embedding.val_sub]
  have y0 : const 0 ≤ y := by
    rw [← CompleteMetricLattice.val_bot (L := G.Sub), ← bound]; exact G.proj_mono _ (indicator_mono (by simp))
  have y1 : y ≤ const (val Z) := by rw [← bound]; exact G.proj_mono _ (indicator_mono (by simpa using le))
  have same : G.proj {(.inr 0 : ℕ ⊕ ℕ)} (.indicator ((place G 1 0).sub U)) = y := by
    rw [hy, ← Ground.proj_relabel (σ := IndexRelabelling.odd.sumMap IndexRelabelling.even) (by simp) (.indicator ((place G 0 0).sub U)),
      Embedding.filt_indicator]
    exact congrArg _ (congrArg _ (move_place (f := IndexRelabelling.odd) (g := IndexRelabelling.even) (s := 0) (e := 0)).symm)
  have on (r) : G.IsSupportedOnFactors {(.inl r : ℕ ⊕ ℕ), .inr 0} ((place G r 0).sub U) := on_placed (by simp) (by simp)
  have key := Ground.inner_le_proj_proj (s := {(.inr 0 : ℕ ⊕ ℕ)}) (on 0).indicator (on 1).indicator
    (by rintro _ ⟨rfl | rfl, h⟩ <;> simp at h ⊢)
  have n := CompleteMetricLattice.val_nonneg Z
  rw [same, ← hy, inner_indicator_indicator, EuclideanCone.inner_self, ← G.inner_proj, RealFiltration.inner_comm,
    inner_indicator_eq_lovasz_val_inf, Pairing.lovasz_eq_intervalIntegral (lipschitzWith_val_inf _) n y0 y1] at key
  have mean : y.lovasz val = val U := (G.mean_proj ..).trans (by rw [mean_indicator, Embedding.val_sub])
  rw [Pairing.lovasz_eq_intervalIntegral lipschitzWith_val n y0 y1] at mean
  simp only [zero_mul, zero_add, inf_bot_eq, CompleteMetricLattice.val_bot, sub_zero] at key mean
  have i1 : IntervalIntegrable (fun t => val ((place G 0 0).sub U ⊓ y.step t)) volume 0 (val Z) :=
    Antitone.intervalIntegrable fun _ _ h => val_mono (inf_le_inf_left _ (y.antitone_step h))
  have i2 : IntervalIntegrable (fun t => val (y.step t)) volume 0 (val Z) :=
    Antitone.intervalIntegrable fun _ _ h => val_mono (y.antitone_step h)
  have := intervalIntegral.integral_mono_on n ((i1.const_mul 2).sub (i2.const_mul (val Z)))
    (intervalIntegrable_const (c := val U - c)) fun t _ => by
      obtain ⟨T, hT, eq⟩ := exists_isRight (S := y.step t) (G.filtOn_proj _ _ t)
      have := far T hT
      rw [dist_eq_val_add_sub, hT.val_inf, inf_right_comm, inf_eq_right.2 le] at this
      simp only [← eq, ← map_inf, Embedding.val_sub]; linarith
  rw [intervalIntegral.integral_sub (i1.const_mul 2) (i2.const_mul _)] at this
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, mean, smul_eq_mul] at this
  linarith

end FontaineMazurTheory.Monodromy.Branches
