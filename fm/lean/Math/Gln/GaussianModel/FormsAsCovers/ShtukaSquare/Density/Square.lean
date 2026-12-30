import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.GeometricallyIrreducible

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Powers.Shtuka
open scoped NumberField
open RamanujanBound.Cusp (GA global)

variable {L Ω Ω' : Lin} [World L] [Arith L] [Tensor Ω] [Tensor Ω'] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {y x : SitedFieldEmbedding (Sht (matrices L) n) Ω}
  {y' x' : SitedFieldEmbedding (Sht (matrices L) n) Ω'} {Λ : ℝ}

def SameFibre (y x : SitedFieldEmbedding (Sht (matrices L) n) Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : (Sht (matrices L) n).Sub ι⦄, legFunctions _ n X → y X = x X

structure IsSquare (y x : SitedFieldEmbedding (Sht (matrices L) n) Ω) : Prop where
  same : SameFibre y x
  le {ι : Type} [Finite ι] (C A : (Sht (matrices L) n).Sub ι) (γ) : exc C (Sht.act _ (resGL n (global γ)) A) ≤ exc (x C) (y A)

theorem IsSquare.of_comp (i : SitedFieldEmbedding Ω Ω') (h : IsSquare y' x') (a : i.comp y = y') (b : i.comp x = x') : IsSquare y x := by
  subst a b; exact ⟨fun _ _ _ m => i.isometry.injective (h.same m), fun C A γ => by simpa using h.le C A γ⟩

theorem IsSquare.rawHull_eq (h : IsSquare y x) (l : 0 ≤ Λ) {N : (Sht (matrices L) n).Sub ι} (m : legFunctions _ n N) (A) :
    rawHull x.range Λ (y N) (y A) = rawHull (legFunctions _ n) Λ N A := by
  refine le_antisymm (le_rawHull fun K k => (rawHull_le l (h.same k ▸ x.range_self K)).trans (by simp)) (le_rawHull fun _ k => ?_)
  obtain ⟨K, rfl⟩ := x.range_apply.1 k
  rw [h.same m, x.excess_hom_eq]; exact Action.rawHull_le _ m l (h.le K A)

variable [NeZero n]

namespace IsSquare
variable (h : IsSquare y x)
include h

theorem excess_le_excess_generic (s : SameFibre y' x') (C A : (Sht (matrices L) n).Sub ι) : exc (x' C) (y' A) ≤ exc (x C) (y A) := exc_point_le_of_orbit (fun _ m => s m) (h.le C A)

protected theorem symm : IsSquare x y := ⟨fun _ _ _ m => (h.same m).symm, fun C A γ => by
  have := h.excess_le_excess_generic (y' := .id _) (x' := Sht.act _ (resGL n (global γ))) (fun _ _ _ m => (legFunctions_iff.1 m γ).symm) A C
  simp only [excess_eq_rank_sub_rank_inf₂, inf_comm (x A), inf_comm C, SitedFieldEmbedding.id_apply] at this ⊢; simp at this ⊢; linarith⟩

theorem comp {σ σ' τ τ' : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)} (a : τ.comp σ = .id _) (b : τ'.comp σ' = .id _) (s : SameFibre σ σ') (t : SameFibre τ τ')
    (keep : ∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι}, legFunctions _ n X → legFunctions _ n (σ X) ∧ legFunctions _ n (τ X)) : IsSquare (y.comp σ) (x.comp σ') := by
  refine ⟨fun _ _ _ m => (h.same (keep m).1).trans (congrArg _ (s m)), fun C A γ => ?_⟩
  have := h.excess_le_excess_generic (y' := (Sht.act _ (resGL n (global γ))).comp τ) (x' := τ') (fun _ _ _ m => (legFunctions_iff.1 (keep m).2 γ).trans (t m)) (σ' C) (σ A)
  rwa [SitedFieldEmbedding.comp_apply, show τ (σ A) = A from congr($a A), show τ' (σ' C) = C from congr($b C)] at this

protected theorem flow (ξ : ℝ) : IsSquare (y.comp (Sht.flow _ n ξ)) (x.comp (Sht.flow _ n ξ)) :=
  have e : (Sht.flow (matrices L) n (-ξ)).comp (Sht.flow _ n ξ) = .id _ := SitedFieldEmbedding.ext fun _ _ _ => by simp [Sht.flow_flow]
  h.comp e e (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun m => ⟨legFunctions_flow m _, legFunctions_flow m _⟩

protected theorem act {g g' : GA (frank n) (Fld n)} (d : g.det = g'.det) : IsSquare (y.comp (Sht.act _ (resGL n g))) (x.comp (Sht.act _ (resGL n g'))) :=
  have e (g) : (Sht.act (matrices L) (resGL n g⁻¹)).comp (Sht.act _ (resGL n g)) = .id _ := SitedFieldEmbedding.ext fun _ _ _ => by simp
  have s {g g' : GA (frank n) (Fld n)} (d : g.det = g'.det) : SameFibre (Sht.act (matrices L) (resGL n g)) (Sht.act _ (resGL n g')) :=
    fun _ _ X m => (adelic _ n).eq_of_det (continuous_adelic X) m 1 (by rw [map_one, mul_one, d])
  h.comp (e g) (e g') (s d) (s (by rw [map_inv, map_inv, d])) fun m => ⟨legFunctions_act m _, legFunctions_act m _⟩

theorem exists_emb [Complete Ω'] (h' : IsSquare y' x') : ∃ φ : PartialFieldEmb (x.range ⊔ y.range) Ω', ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), φ (y X) = y' X ∧ φ (x X) = x' X := by
  let G := Σ' (ι : Type) (_ : Finite ι), (Sht (matrices L) n).Sub ι
  have (g : G) : Finite g.1 := g.2.1
  have : SameType (x.transfer x') (fun g : G => y g.2.2) fun g => y' g.2.2 := fun α _ p g _ k => by
    obtain ⟨C, rfl⟩ := x.range_apply.1 k
    have := (h.excess_le_excess_generic h'.same C (blockOf (fun g : G => g.2.2) p g)).antisymm (h'.excess_le_excess_generic h.same ..)
    simpa [excess_eq_rank_sub_rank_inf₂, inf_comm] using this
  refine ⟨this.extend.restrict (sup_le (SubField.le_adjoin _ _) (y.range_le.2 fun ι f X => SubField.adjoin_self _ (fun g : G => y g.2.2) ⟨ι, f, X⟩)),
    fun {ι} f X => ⟨this.extend_gen ⟨ι, f, X⟩, (this.extend_const (x.range_self X)).trans (by simp)⟩⟩

end IsSquare

theorem sameFibre_points {B : Base} {y x : B.Point L n} (e : ∀ i, (y.pt i).g = (x.pt i).g) : SameFibre y.emb x.emb := fun ι _ X m => eq_of_forall_dist_le fun ε p => by
  obtain ⟨S, s, h⟩ := dist_values_le m (hasValues_val X) p
  rw [x.emb_eq, y.emb_eq]
  refine dist_ultralimit_le ?_
  filter_upwards [y.tendsto.eventually_mem s, x.tendsto.eventually_mem s, x.tendsto.eventually (eventually_isLinear _)] with i a b lin
  obtain ⟨δ, lin⟩ := lin.1.exists_linear
  obtain ⟨A, r⟩ := exists_restrictScalarsGL_eq lin
  simpa only [dist_self, zero_add, (Kbar L).incl.isometry.dist_eq] using h _ a _ b (δ := δ) (A := A) (by rw [e, r]) r.symm

theorem exc_le_exc_of_dist_le {C A : Ω.Sub ι} {C' A' : Ω'.Sub ι} (c : rk C' = rk C) (a : rk A' = rk A) (h : dist C A ≤ dist C' A') : exc C A ≤ exc C' A' := by
  simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, inf_comm A, inf_comm A'] at h ⊢; linarith

theorem exc_act_le_exc_emb {B : Base} {y x : B.Point L n} (std : ∀ i g, (x.pt i).g * g = g * (x.pt i).g)
    (later : ∀ P : FarPoint n → FarPoint n → Prop, (∀ᶠ a in generic (matrices L) n, ∀ᶠ β in directions a.g, P a ⟨a.g, β⟩) → ∀ᶠ i in B.𝒰, P (x.pt i) (y.pt i))
    (C A : (Sht (matrices L) n).Sub ι) (γ) : exc C (Sht.act _ (resGL n (global γ)) A) ≤ exc (x.emb C) (y.emb A) := by
  refine exc_le_exc_of_dist_le (by simp) (by simp) (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨Y, v, -⟩ := Sht.exists_values A
  obtain ⟨Z, w, -⟩ := Sht.exists_values C
  obtain ⟨f, tf, eq⟩ := exists_turn L n γ
  have a := tendsto_dist_ultralimit (𝒰 := B.𝒰) (X := fun i => Z (x.pt i)) (Y := fun i => Y ⟨(x.pt i).g, f (x.pt i).α⟩)
  have b := tendsto_dist_ultralimit (𝒰 := B.𝒰) (X := fun i => Z (x.pt i)) (Y := fun i => Y (y.pt i))
  refine ((x.generic.emb.isometry.dist_eq _ _).symm.trans (congrArg₂ dist (w.emb_eq x.generic) (eq x.generic std v))).trans_le ((le_of_tendsto_of_tendsto a (b.add_const ε) ?_).trans_eq ?_)
  · refine (later (fun a b => (∀ g, a.g * g = g * a.g) → dist (Z a) (Y ⟨a.g, f a.α⟩) ≤ dist (Z a) (Y b) + ε) ?_).mono fun i k => k (std i)
    exact (tf (directions_dist_le v p)).mono fun a k => eventually_imp_distrib_left.2 fun s => k s _
  rw [← ((Kbar L).incl.upow B.𝒰).isometry.dist_eq, x.incl_emb, y.incl_emb, w.emb_eq x.generic, v.emb_eq y.generic]

variable (L n) in
theorem exists_isSquare : ∃ (B : Base) (y x : B.Point L n), IsSquare y.emb x.emb := by
  let D : Filter (Fin n → 𝓞 (Fld n)) := comap intDir (directions 1)
  have : D.NeBot := comap_neBot fun _ m => exists_int m
  let 𝓕 := (atTop : Filter ℕ).curry (D.curry D)
  have : 𝓕.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => let ⟨_, h⟩ := (mem_curry_iff.1 m).exists; let ⟨_, h⟩ := (eventually_curry_iff.1 h).exists; ⟨_, h.exists.choose_spec⟩
  have : Countable (𝓞 (Fld n)) := Countable.of_equiv _ (Module.Free.chooseBasis ℤ (𝓞 (Fld n))).equivFun.symm.toEquiv
  obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × (Fin n → 𝓞 (Fld n)) × (Fin n → 𝓞 (Fld n)))
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (h := NeBot.comap_of_surj ‹𝓕.NeBot› onto)
  have t : Tendsto e 𝒰 𝓕 := tendsto_iff_comap.2 le
  have lat := (tendsto_shrink_stableRecedingFilter (n := n)).comp tendsto_natCast_atTop_atTop
  have most {P : FarPoint n → Prop} (h : ∀ᶠ x in generic (matrices L) n, P x) : ∀ᶠ i : ℕ in atTop, ∀ᶠ α in D, P ⟨shrink n i, intDir α⟩ :=
    (lat.eventually (eventually_most _ h)).mono fun i k => by rw [Function.comp_apply, directions_shrink] at k; exact k.comap _
  have tx : Tendsto (fun p => ⟨shrink n (p.1 : ℕ), intDir p.2.1⟩) 𝓕 (generic (matrices L) n) := fun _ m => (most m).mono fun _ k => k.mono fun _ k => Eventually.of_forall (f := D) fun _ => k
  have ty : Tendsto (fun p => ⟨shrink n (p.1 : ℕ), intDir p.2.2⟩) 𝓕 (generic (matrices L) n) := fun _ m => (most m).mono fun _ k => Eventually.of_forall (f := D) fun _ => k
  refine ⟨⟨𝒰, fun i => (density (shrink n (e i).1)).log, Real.tendsto_log_atTop.comp (tendsto_density.comp ((tendsto_lattice _).comp (tx.comp t)))⟩,
    ⟨_, ty.comp t, by simpa using tendsto_const_nhds⟩, ⟨_, tx.comp t, by simpa using tendsto_const_nhds⟩, sameFibre_points fun _ => rfl, exc_act_le_exc_emb (fun _ => shrink_comm _) fun P h => ?_⟩
  refine t.eventually (p := fun p => P ⟨shrink n p.1, intDir p.2.1⟩ ⟨shrink n p.1, intDir p.2.2⟩) ((most h).mono fun i k => k.mono fun α k => ?_)
  rw [directions_shrink] at k; exact k.comap intDir

variable (L n)

structure GenericPair where
  B : Base
  (y x : B.Point L n)
  isSquare : IsSquare y.emb x.emb

def genericPair : GenericPair L n := Classical.choice (let ⟨B, y, x, h⟩ := exists_isSquare L n; ⟨B, y, x, h⟩)

def SquareField.field : SubField ((genericPair L n).B.Field L) := (genericPair L n).x.emb.range ⊔ (genericPair L n).y.emb.range

abbrev SquareField : Lin := (SquareField.field L n).lin

namespace SquareField

def fst : SitedFieldEmbedding (Sht (matrices L) n) (SquareField L n) := (genericPair L n).y.emb.codRestrict (field L n) fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)
def snd : SitedFieldEmbedding (Sht (matrices L) n) (SquareField L n) := (genericPair L n).x.emb.codRestrict (field L n) fun _ _ X => SubField.sup_left (SitedFieldEmbedding.range_self _ X)

variable {L n}

@[simp] theorem incl_fst (X : Lin.Sub _ ι) : (field L n).incl (fst L n X) = (genericPair L n).y.emb X := (field L n).incl_toLin (SubField.sup_right (SitedFieldEmbedding.range_self _ X))
@[simp] theorem incl_snd (X : Lin.Sub _ ι) : (field L n).incl (snd L n X) = (genericPair L n).x.emb X := (field L n).incl_toLin (SubField.sup_left (SitedFieldEmbedding.range_self _ X))

theorem isSquare : IsSquare (fst L n) (snd L n) := (genericPair L n).isSquare.of_comp (field L n).incl (SitedFieldEmbedding.ext fun _ _ => incl_fst) (SitedFieldEmbedding.ext fun _ _ => incl_snd)

theorem mem {k : SubField (SquareField L n)} (a : (fst L n).range ≤ k) (b : (snd L n).range ≤ k) (X : (SquareField L n).Sub ι) : k X := by
  have : field L n ≤ k.image (field L n).incl :=
    sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, b (SitedFieldEmbedding.range_self _ X), incl_snd X⟩) ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, a (SitedFieldEmbedding.range_self _ X), incl_fst X⟩)
  obtain ⟨Y, m, e⟩ := this ((field L n).incl_mem X)
  exact (field L n).incl.isometry.injective e ▸ m

theorem hom_ext {φ ψ : SitedFieldEmbedding (SquareField L n) Ω} (a : φ.comp (fst L n) = ψ.comp (fst L n)) (b : φ.comp (snd L n) = ψ.comp (snd L n)) : φ = ψ :=
  SitedFieldEmbedding.ext fun _ _ => mem (k := .equalizer φ ψ) ((SitedFieldEmbedding.range_le _).2 fun _ _ X => congr($a X)) ((SitedFieldEmbedding.range_le _).2 fun _ _ X => congr($b X))

theorem exists_lift [Complete Ω] (h : IsSquare y x) : ∃ φ : SitedFieldEmbedding (SquareField L n) Ω, φ.comp (fst L n) = y ∧ φ.comp (snd L n) = x := by
  obtain ⟨φ, e⟩ := (genericPair L n).isSquare.exists_emb h
  exact ⟨φ.after (field L n).incl fun _ _ => (field L n).incl_mem, SitedFieldEmbedding.ext fun _ _ X => (congrArg (φ ·) (incl_fst X)).trans (e X).1,
    SitedFieldEmbedding.ext fun _ _ X => (congrArg (φ ·) (incl_snd X)).trans (e X).2⟩

end SquareField
end FormsAsCovers.Blur.Dense
