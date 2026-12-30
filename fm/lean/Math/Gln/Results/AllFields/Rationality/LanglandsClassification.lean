import Gln.Results.AllFields.Rationality.Steps
import Gln.Results.AllFields.Rationality.InducedSocle
import Gln.Reciprocity.LocalLanglands.Conjugates.BernsteinZelevinsky
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped TensorProduct Classical

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
namespace GhSocle
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.GeometricLemma
open LocalHarmonicAnalysis.Jac hiding act AA
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu

theorem exponents {α : Type} (φ : Multiset (α × ℝ)) : ∃ l : List ℝ, l.Pairwise (· < ·) ∧ (∀ t ∈ l, ∃ a ∈ φ, a.2 = t) ∧
    (l.flatMap fun t => (φ.filter fun a => a.2 = t).toList : List _) = φ := by
  refine ⟨(φ.map Prod.snd).toFinset.sort, (Finset.sortedLT_sort _).pairwise, fun t h => by simpa using h, ?_⟩
  rw [← Multiset.coe_bind, Finset.sort_eq]
  ext a
  simp only [Multiset.coe_toList, Multiset.count_bind, Multiset.count_filter]
  refine (Finset.sum_ite_eq (φ.map Prod.snd).toFinset a.2 fun _ => φ.count a).trans (ite_eq_left_iff.2 fun h => ?_)
  exact (Multiset.count_eq_zero.2 fun m => h (Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ m))).symm

open AutomorphicRepresentationsGL (rec' reindexToFin)
open LocalHarmonicAnalysis.LinkedSegments (cl class_reindex)
open LocalLanglandsTheory.ConjugatesUnderAutComplex.All (ht)
variable {x : WeilDeligneTheory.Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Rp (GLv ι x.v)}

theorem rc : BernsteinZelevinskyTheory.Rc x (rec' x) := BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (isRec ht x)

theorem segment (g : τ.Good) {a} (e : rec' x _ τ = {a}) : IsSegmentClass (cl τ) ∧ nx (cl τ) = a.2 := by
  obtain ⟨Δ, s, -, h⟩ := AutomorphicRepresentationsGL.Lt.seg_ex LocalCoefficients.wlf ht g e
  have S : IsSegmentClassOf (cl τ) (cl Δ.σ) Δ.k := ⟨_, _, _, _, s, class_reindex _ g, rfl⟩
  have : Nonempty (Fin Δ.m) := ⟨⟨0, s.1.1⟩⟩
  refine ⟨⟨_, _, S⟩, S.nx.trans (normalizedExponent_eq_of_centralExponent s.1.2.1 fun m => ?_)⟩
  obtain ⟨ω, c⟩ := AutomorphicRepresentationsGL.Lt.exists_isLocalCentralCharacter s.1.2.1
  refine ⟨ω (unif x.v ^ m), (congrArg _ (Units.ext (Jac.uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize unif x.v ^ m = u; simp [diagonal_apply]))).trans (c _), ?_⟩
  rw [AutomorphicRepresentationsGL.Lt.expo LocalCoefficients.wlf ht s.1.2.1 h ω c, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]; simp

theorem product {φ : Multiset (BernsteinZelevinskyTheory.Sg x)} {t : ℝ} (h : ∀ a ∈ φ, a.2 = t) : BernsteinZelevinskyTheory.EmbedsInInducedParameters (rec' x) φ (φ.toList.map BernsteinZelevinskyTheory.s1) := by
  have := BernsteinZelevinskyTheory.langlands_embedsInInduced_of_pairwise_not_precedes LocalCoefficients.wlf rc (l := φ.toList) (List.pairwise_of_forall_mem_list fun a m b k p => (prec_lt p).ne
    ((h b (Multiset.mem_toList.1 k)).trans (h a (Multiset.mem_toList.1 m)).symm))
  rwa [BernsteinZelevinskyTheory.ml, Multiset.coe_toList] at this

theorem block [Nonempty ι] (g : τ.Good) {t : ℝ} (h : ∀ a ∈ (rec' x _ τ : Multiset (BernsteinZelevinskyTheory.Sg x)), a.2 = t) :
    AutomorphicRepresentationsGL.Generic (reindexToFin τ) (WeilDeligneTheory.psi x) ∧ IsTwistedTempered τ t := by
  have g' : (reindexToFin τ).Good := good_reidx _ g
  have e : rec' x _ (reindexToFin τ) = rec' x _ τ := rc.rx _ g
  refine ⟨(zelevinskyGenericUnlinked_of_localLanglandsGL LocalCoefficients.wlf ht x _ _ _ g' (LocalCoefficients.wlf.psi.std x).2).2 (e ▸ fun a m b k p => (prec_lt p).ne ((h a m).trans (h b k).symm)), ?_⟩
  have E := product h
  obtain ⟨β, π, d⟩ := BernsteinZelevinskyTheory.exists_dat rc (E.dim rc).2 ((E.dim rc).1.symm.trans (BernsteinZelevinskyTheory.dim_reciprocity_eq_card rc g))
  obtain ⟨a, ha, k⟩ := d.fn
  refine twistedTempered_of_homogeneous (M := List.ofFn fun i => cl (π i)) (List.ne_nil_of_mem (List.mem_ofFn.2 ⟨β.blk ⟨0, Fintype.card_pos⟩, rfl⟩))
    (List.forall_mem_ofFn_iff.2 fun i => ?_) ⟨_, _, β, π, g', class_reindex _ g, ⟨d.1, rfl⟩, BernsteinZelevinskyTheory.EmbedsInInducedParameters.any rc g' d (e.symm ▸ E)⟩
  exact h (a i) (Multiset.mem_toList.1 (ha ▸ List.mem_ofFn.2 ⟨i, rfl⟩)) ▸ segment (d.1 i) (k i)

theorem blocks (φ : Multiset (BernsteinZelevinskyTheory.Sg x)) : ∃ l : List ℝ, l.Pairwise (· < ·) ∧ BernsteinZelevinskyTheory.EmbedsInInducedParameters (rec' x) φ (l.map fun t => φ.filter fun a => a.2 = t) := by
  obtain ⟨l, o, ne, e⟩ := exponents φ
  have E := fun t => product (φ := φ.filter fun a => a.2 = t) fun a => Multiset.of_mem_filter
  obtain ⟨φ', h⟩ := BernsteinZelevinskyTheory.exists_embedsInInduced rc (L := l.map fun t => φ.filter fun a => a.2 = t) (List.forall_mem_map.2 fun t m => by
    obtain ⟨a, m, k⟩ := ne t m
    have : BernsteinZelevinskyTheory.s1 a ∈ _ := List.mem_map_of_mem (Multiset.mem_toList.2 (Multiset.mem_filter.2 ⟨m, k⟩ : a ∈ φ.filter fun a => a.2 = t))
    exact ((E t).dim rc).1 ▸ (BernsteinZelevinskyTheory.dim_segmentParameter_pos LocalCoefficients.wlf a).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem this)))
  have k := h.stage rc (Ms := l.map fun t => (φ.filter fun a => a.2 = t).toList.map BernsteinZelevinskyTheory.s1)
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t _ => E t)))
  rw [← List.flatMap_def, ← List.map_flatMap] at k
  have m : ∀ {t a}, a ∈ (φ.filter fun a => a.2 = t).toList → a.2 = t := fun h => (Multiset.mem_filter.1 (Multiset.mem_toList.1 h)).2
  have e' : φ' = φ := (k.lang LocalCoefficients.wlf rc (List.pairwise_flatMap.2 ⟨fun t _ => List.pairwise_of_forall_mem_list fun a u b w p =>
    (prec_lt p).ne ((m w).trans (m u).symm), o.imp fun lt a u b w p => (prec_lt p).not_gt (by rwa [m u, m w])⟩)).trans e
  exact ⟨l, o, by rwa [e'] at h⟩
end GhSocle

open GhSocle LocalHarmonicAnalysis in
theorem socle : St_socle := fun x n ρ _ g => ⟨admissible_of_smooth_irreducible_GL _ _ g.1 g.2, by
  obtain ⟨l, o, E⟩ := blocks (AutomorphicRepresentationsGL.rec' x _ ρ)
  obtain ⟨β, τ, d⟩ := BernsteinZelevinskyTheory.exists_dat rc (E.dim rc).2 ((E.dim rc).1.symm.trans ((BernsteinZelevinskyTheory.dim_reciprocity_eq_card rc g).trans (Fintype.card_fin n)))
  obtain ⟨T, h⟩ := BernsteinZelevinskyTheory.EmbedsInInducedParameters.any rc g d E
  obtain ⟨e, rfl, k⟩ := d.fn
  have b := fun i => have : Nonempty (β.B i) := (β.surj i).elim fun a h => ⟨⟨a, h⟩⟩
    block (d.1 i) (t := e i) fun a m => by rw [k i] at m; exact (Multiset.mem_filter.1 m).2
  have s := fun {S S'} => GhSocleA.socle_le (fun i => (b i).2) (fun i j l => List.pairwise_ofFn.1 o l) g g (S := S) (S' := S')
  exact ⟨β, τ, e, T, fun i => ⟨d.1 i, (b i).1, k i⟩, h, fun T' h' => (s h' h).antisymm (s h h')⟩⟩

end SectionsAndComplements.Close.RationalityOfParameters
