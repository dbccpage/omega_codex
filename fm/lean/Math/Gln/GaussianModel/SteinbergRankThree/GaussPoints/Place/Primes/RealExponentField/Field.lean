import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.TranscendentalPowers

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function
open Maass.Adic (Scalars)

variable {K F F' Ω : Lin} [Tensor K] [Tensor F] [Tensor F'] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ]

structure Poly (K : Lin) (ι : Type) where
  {α : Type}
  [fintype : Fintype α]
  e : α → ℝ
  Y : K.Sub (α × ι)

attribute [instance] Poly.fintype

variable (j : SitedFieldEmbedding K F) (t : AddChar ℝ (Scalars F))

namespace Poly
variable (P Q : Poly K ι)

def val : F.Sub ι := value j t P.e P.Y

abbrev sup : Poly K ι := ⟨Sum.elim P.e Q.e, P.Y.map (push .inl) ⊔ Q.Y.map (push .inr)⟩

abbrev map (f : Mat ι κ) : Poly K κ := ⟨P.e, P.Y.map (each f)⟩

abbrev move (φ : Emb K K) (c : ℝ) : Poly K ι := ⟨(c * P.e ·), φ P.Y⟩

def of (e : ι → ℝ) (X : K.Sub ι) : Poly K ι := letI := Fintype.ofFinite ι; ⟨e, X.map apart⟩

@[simp] theorem val_sup : (P.sup Q).val j t = P.val j t ⊔ Q.val j t := by simp only [val, value_sup, value_push]; rfl

@[simp] theorem val_map (f : Mat ι κ) : (P.map f).val j t = (P.val j t).map f := value_each ..

@[simp] theorem val_perm (g) : (P.move (perm g) 1).val j t = perm g (P.val j t) := by
  have (c : Scalars F) : (perm g).onMap (Scalars.val c) = Scalars.val c := by
    simpa [Reduction.ValuationRanks.Valuations.smul_def] using Reduction.ValuationRanks.Valuations.perm_smul c (1 : F.Map Unit Unit) g
  simp [val, value, ev, this]

@[simp] theorem val_of (e) (X : K.Sub ι) : (of e X).val j t = (weigh fun a => Scalars.val (t (e a))).image (j X) :=
  letI := Fintype.ofFinite ι; value_apart ..

theorem val_const (X : K.Sub ι) : (of 0 X).val j t = j X := by ext; simp

theorem val_number (s) : (of (Sum.elim 0 fun _ => s) (1 : K.Map Unit Unit).graph).val j t = (Scalars.val (t s)).graph := by
  ext v; simp only [val_of, Hom.map_graph, Hom.onMap_one, Lin.Map.mem_image, Lin.Map.mem_graph]
  refine ⟨by rintro ⟨u, h, rfl⟩; ext; simp [← show u (.inl ()) = u (.inr ()) from congrFun h ()]; rfl, fun h => ⟨fun _ => v (.inl ()), rfl, ?_⟩⟩
  rw [weigh_apply]; ext (_ | _); exacts [by simp, congrFun h ()]

theorem val_mem {C : Class F} (k : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), C (j X)) (n : ∀ s, C.HasMap (Scalars.val (t s))) : C (P.val j t) :=
  Class.HasMap.image (.comp (.ofMat _) (.comp (.ofMat _) (.comp (.pi fun _ => n _) (.ofMat _)))) (k _)

end Poly

structure Rational : Prop extends Generic j t where
  dense {ι : Type} [Finite ι] : DenseRange (Poly.val (ι := ι) j t)

variable {j t}

def Generic.field (h : Generic j t) : SubField F :=
  let D {ι : Type} [Finite ι] (A : F.Sub ι) := A ∈ closure (.range (Poly.val j t))
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A} (a : D A) : D (A.map f) :=
    map_mem_closure (by fun_prop) a (Set.forall_mem_range.2 fun P => ⟨_, P.val_map j t f⟩)
  have sup {ι : Type} [Finite ι] {A B : F.Sub ι} (a : D A) (b : D B) : D (A ⊔ B) :=
    map_mem_closure₂ (by fun_prop) a b (by rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩; exact ⟨_, P.val_sup j t Q⟩)
  have top {ι : Type} [Finite ι] : D (⊤ : F.Sub ι) := subset_closure ⟨_, (Poly.val_const j t ⊤).trans j.map_top⟩
  have cut {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A} (a : D A) : D (A ⊓ ker f) :=
    closure_closure.le <| map_mem_closure (f := (· ⊓ ker f)) (by fun_prop) a <| Set.forall_mem_range.2 fun P => Metric.mem_closure_range_iff.2 fun ε p =>
      let ⟨w, X, d⟩ := h.exists_ker P.e P.Y f p; ⟨⟨w.d, X⟩, d⟩
  have inf {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A B} (a : D A) (b : D B) : D (A ⊓ B.comap f) := by
    have : D (A.prod B) := by
      convert sup (map .inl a) (map .inr b)
      refine le_antisymm (fun v m => Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_map.2 ⟨_, (mem_prod.1 m).1, rfl⟩, _, Lin.Sub.mem_map.2 ⟨_, (mem_prod.1 m).2, rfl⟩,
        by ext (_ | _) <;> simp⟩) (sup_le (map_le_iff.2 fun _ _ => by simpa) (map_le_iff.2 fun _ _ => by simpa))
    convert map .fst (cut (f.comp .fst - .snd) this); ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]
  { Mem := D, top, inf := fun a b => by simpa using inf 1 a b, map := map _, comap := fun b => by simpa using inf _ top b
    closed _ _ := isClosed_closure
    perm_mem g _ a := map_mem_closure (perm g).continuous a (Set.forall_mem_range.2 fun P => ⟨_, P.val_perm j t g⟩) }

variable (K) in
theorem exists_rational [CharZero (Scalars K)] : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (j : SitedFieldEmbedding K F) (t : _), Rational j t := by
  obtain ⟨F, _, _, j, t, h⟩ := exists_generic K
  let N := h.field; let i := j.codRestrict N fun _ _ X => subset_closure ⟨_, Poly.val_const j t X⟩
  have (s : ℝ) : ∃ c : Scalars N.lin, N.incl.onMap (Scalars.val c) = Scalars.val (t s) := by
    have m : N (Scalars.val (t s)).graph := subset_closure ⟨_, Poly.val_number j t s⟩
    have e : N.incl (N.toLin.onMap (Scalars.val (t s))).graph = (Scalars.val (t s)).graph := by rw [PHom.graph_onMap _ m]; exact N.incl_toLin m
    exact ⟨⟨N.toLin.onMap (Scalars.val (t s)), N.incl.on_iff.1 (by rw [e]; exact (t s).on_val)⟩, Lin.Map.graph_injective ((Hom.map_graph _).symm.trans e)⟩
  choose c hc using this
  have inj := (N.incl.onMap_injective (ι := Unit) (κ := Unit)).comp Scalars.val_injective
  let u : AddChar ℝ (Scalars N.lin) := ⟨c, inj (by simp [hc]), fun _ _ => inj (by simp [hc, t.map_add_eq_mul])⟩
  have eq {ι α : Type} [Finite ι] [Fintype α] (e) (Y : K.Sub (α × ι)) : value j t e Y = N.incl (value i u e Y) := by
    simp [value, ev, u, hc, show N.incl (i Y) = j Y from j.incl_codRestrict ..]
  refine ⟨N.lin, _, inferInstance, i, u, ⟨fun Y i => by simpa [eq] using h.rk_le Y i, fun Y w => by simpa [eq] using h.le_rk Y w⟩,
    Metric.denseRange_iff.2 fun A ε p => (Metric.mem_closure_range_iff.1 (N.incl_mem A) ε p).imp fun P d => by simpa [Poly.val, eq] using d⟩

namespace Rational
variable (h : Rational j t)
include h

theorem exists_point [Complete Ω] (b : ∀ {ι : Type} [Finite ι], Poly K ι → Ω.Sub ι)
    (rank : ∀ {ι : Type} [Finite ι] (P : Poly K ι), rk (b P) = rk (P.val j t)) (sup : ∀ {ι : Type} [Finite ι] (P Q : Poly K ι), b P ⊔ b Q ≤ b (P.sup Q))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (P) (f : Mat ι κ), (b P).map f ≤ b (P.map f))
    (copy : ∀ {ι : Type} [Finite ι] (P : Poly K ι) (g), b (P.move (perm g) 1) = perm g (b P)) :
    ∃ z : Galois.Point F Ω, ∀ {ι : Type} [Finite ι] (P : Poly K ι), z (P.val j t) = b P := by
  have le {ι : Type} [Finite ι] (P Q : Poly K ι) : exc (b P) (b Q) ≤ exc (P.val j t) (Q.val j t) := by
    simpa [exc, rank] using rk_mono (sup P Q)
  have ex (ι : Type) [Finite ι] : ∃ z : F.Sub ι → Ω.Sub ι, Continuous z ∧ ∀ P : Poly K ι, z (P.val j t) = b P := by
    let := PseudoMetricSpace.induced (Poly.val (ι := ι) j t) inferInstance
    have u : UniformContinuous (b (ι := ι)) := (LipschitzWith.mk_one fun P Q => show _ ≤ dist (P.val j t) (Q.val j t) by
      simp only [dist_eq_excess_add_excess]; exact add_le_add (le ..) (le ..)).uniformContinuous
    exact ⟨_, (uniformContinuous_uniformly_extend ⟨rfl⟩ h.dense u).continuous, uniformly_extend_of_ind ⟨rfl⟩ h.dense u⟩
  choose z c e using ex
  have r {ι : Type} [Finite ι] (A) : rk (z ι A) = rk A := h.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [e, rank])
  have x {ι : Type} [Finite ι] : ∀ A B, exc (z ι A) (z ι B) ≤ exc A B := h.dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (by simp [e, le])
  have m {ι κ : Type} [Finite ι] [Finite κ] (f A) : (z ι A).map f ≤ z κ (A.map f) :=
    h.dense.induction_on A (isClosed_le (by fun_prop) (by fun_prop)) fun P => by rw [← P.val_map, e, e]; apply map
  exact ⟨⟨⟨⟨z _, rk_eq_card.1 (by simp [r]), rk_eq_zero.1 (by rw [r, rk_bot]), fun l => map_le_iff.1 <| (m ..).trans <|
    excess_eq_zero₂.1 (((x ..).trans_eq (excess_eq_zero₂.2 (map_le_iff.2 l))).antisymm (exc_nonneg ..))⟩, r⟩,
    fun g A => h.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun P => by simp only [← P.val_perm, e, copy]⟩, e _⟩

theorem exists_dilation [Complete F] (σ : SitedFieldEmbedding K K) {c : ℝ} (n : c ≠ 0) :
    ∃ ψ : SitedFieldEmbedding F F, ∀ {ι : Type} [Finite ι] (P : Poly K ι), ψ (P.val j t) = P.val (j.comp σ) (t.mulShift c) := by
  obtain ⟨z, e⟩ := h.exists_point (Poly.val (j.comp σ) (t.mulShift c)) (fun P => (h.dilate σ n).rk_eq _ _ h.1) (by simp) (by simp) (by simp)
  exact ⟨z.toSitedFieldEmbedding fun _ _ => h.dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun P Q => by
    rw [← z.rk_eq, ← P.val_sup, e, e, e, P.val_sup], e⟩

end Rational
end SteinbergRankThree.Gauss.Primes.Numbers
