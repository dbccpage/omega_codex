import Gln.Results.AllFields.Constituents.Coarsening
import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Functoriality.Statements.PadicGroups.Segments.SubquotientDuals

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace SectionsAndComplements.Close.Gs.ZelevinskyInduction
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Rc Dat SubquotientOfInducedParameters Sg ml s1 exists_dat exists_blocks_refinement dim_reciprocity_eq_card blocks_list forall_embeds_in_singleton self_aux dual_symm langlands_embedsInInduced_of_pairwise_not_precedes sorted dims isGenericParameter_segment isGenericParameter_eq_of_cuspidalSupport_eq
  GP_iff_unlinked exists_isGenericParameter_subquotient sup_list sum_s1 sup_ne)
open SymmetricPowerDeduction.Loc (sup parameterDim dualP Unlinked)
open WeilDeligneTheory (Pt Par GoodPsi)

theorem subQ_th {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)}
    {ρ : Rp (GLv (Fin n) v)} : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace (rv β) (rπ π) 0) (th ρ) := fun ⟨A, le, i, T, a, b⟩ => by
  let S : (GLv (Fin n) v → ⨂[ℂ] k, (rπ π k).Y) →ₗ[ℂ] (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) :=
    LinearMap.funLeft ℂ _ starGL ∘ₗ (NN π).symm.toLinearMap.compLeft _
  have hS : ∀ f, S f = ((NN π).symm ∘ f) ∘ starGL := fun _ => rfl
  have eS : ∀ g f, S (rt g f) = rt (starGL g) (S f) := fun g f => funext fun u => by simp [hS, rt, starGL_mul]
  refine ⟨ParabolicInducedSpace (rv β) (rπ π) 0 ⊓ A.comap S, inf_le_left, fun g f hf => ⟨AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ g f hf.1, ?_⟩, T ∘ₗ S,
    eq_top_iff.2 fun y _ => ?_, fun g f hf => (congrArg T (eS g f)).trans (b (starGL g) _ hf.2)⟩
  · show S _ ∈ A
    rw [eS]; exact i _ _ hf.2
  · obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
    have e : S ((NN π ∘ f) ∘ starGL) = f := funext fun g => by simp [hS]
    exact ⟨_, ⟨S2 (le hf), show S _ ∈ A from e.symm ▸ hf⟩, congrArg T e⟩

variable {x : Pt} {r : AutomorphicRepresentationsGL.RecFun x} (P : Rc x r) {φ φ' : Par x} {L L' A B M : List (Par x)}
include P

theorem stage {Ms} (h : List.Forall₂ (SubquotientOfInducedParameters r) L Ms) : SubquotientOfInducedParameters r φ L → SubquotientOfInducedParameters r φ Ms.flatten := by
  rintro ⟨n, ρ, β, π, a, b, ⟨g, rfl⟩, s⟩
  obtain ⟨M, rfl⟩ : ∃ M : Fin β.r → _, List.ofFn M = Ms := ⟨fun i => Ms[i.val]'(by simp [← h.length_eq]), List.ext_getElem
    (by simp [← h.length_eq]) (by simp)⟩
  have h : ∀ i, SubquotientOfInducedParameters r (r _ (π i)) (M i) := fun i => by simpa using h.get (i := i) (by simp) (by simp)
  choose β' σ d using fun i => exists_dat P ((h i).dim P).2 (((h i).dim P).1.symm.trans (dim_reciprocity_eq_card P (g i)))
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  exact ⟨n, ρ, γ, _, a, b, R.dat P d,
    refine_subQ R (fun i => LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SubquotientOfInducedParameters.any P (good_reidx _ (g i)) (d i) (by rw [P.rx _ (g i)]; exact h i)) s⟩

theorem coarsen {Ms : List (List (Par x))} (ne : ∀ M ∈ Ms, M ≠ []) (h : SubquotientOfInducedParameters r φ Ms.flatten) :
    ∃ L, List.Forall₂ (SubquotientOfInducedParameters r) L Ms ∧ SubquotientOfInducedParameters r φ L := by
  have p := (h.dim P).2
  obtain ⟨n, ρ, γ', π', g, rfl, d, e⟩ := id h
  obtain ⟨β, M, rfl, c⟩ := blocks_list (n := n) Ms (fun M => (M.map parameterDim).sum) (fun M hM => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ne M hM)
    exact (p a (List.mem_flatten.2 ⟨M, hM, ha⟩)).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem ha)))
    (by rw [← d.sum P, List.map_flatten, List.sum_flatten, List.map_map]; rfl)
  choose β' σ d' using fun i => exists_dat P (L := M i) (fun a ha => p a (List.mem_flatten.2 ⟨_, by simp, ha⟩)) (c i).symm
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨α, gα, a, b⟩ := coarsen_subQ R (fun i => (d' i).1) g (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SubquotientOfInducedParameters.any P g (R.dat P d') h)
  refine ⟨_, List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩, n, ρ, β, α, g, rfl, ⟨gα, rfl⟩, a⟩
  simp only [List.get_ofFn]
  exact ⟨_, _, _, _, good_reidx _ (gα _), P.rx _ (gα _), d' _, b _⟩

theorem ins (h : SubquotientOfInducedParameters r φ (A ++ φ' :: B)) (k : SubquotientOfInducedParameters r φ' M) : SubquotientOfInducedParameters r φ (A ++ M ++ B) := by
  have p := (h.dim P).2
  have := stage P (List.rel_append ((forall_embeds_in_singleton P fun a ha => p a (by simp [ha])).imp fun _ _ => LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.sq)
    (.cons k ((forall_embeds_in_singleton P fun a ha => p a (by simp [ha])).imp fun _ _ => LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.sq))) h
  simpa [← List.flatMap_def] using this

theorem grp (h : SubquotientOfInducedParameters r φ (A ++ M ++ B)) (ne : M ≠ []) : ∃ ψ, SubquotientOfInducedParameters r ψ M ∧ SubquotientOfInducedParameters r φ (A ++ ψ :: B) := by
  have p := (h.dim P).2
  obtain ⟨L, a, b⟩ := coarsen P (φ := φ) (Ms := A.map (fun a => [a]) ++ M :: B.map fun a => [a]) (by simp; grind)
    (by simpa [← List.flatMap_def] using h)
  have k : ∀ {L A : List (Par x)}, (∀ a ∈ A, 0 < parameterDim a) → List.Forall₂ (SubquotientOfInducedParameters r) L (A.map fun a => [a]) → L = A := fun {L A} p h =>
    List.forall₂_eq_eq_eq.le _ _ ((List.forall₂_and_left _ _).2 ⟨p, (List.forall₂_map_right_iff.1 h).flip⟩ |>.imp
      (fun a b h => ((self_aux P h.1).2 _ h.2).symm)) |>.symm
  have a1 := List.forall₂_take_append _ _ _ a
  have a2 := List.forall₂_drop_append _ _ _ a
  rw [← List.take_append_drop (A.map fun a => [a]).length L, k (fun a ha => p a (by simp [ha])) a1] at b
  obtain ⟨ψ, L', c, d, e⟩ := List.forall₂_cons_right_iff.1 a2
  exact ⟨ψ, c, by rwa [e, k (fun a ha => p a (by simp [ha])) d] at b⟩

variable (K : AutomorphicRepresentationsGL.GK)
include K

theorem reciprocity_dual_eq_of_isDual {ι : Type} [Fintype ι] [DecidableEq ι] {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) (d : AutomorphicRepresentationsGL.IsDual ρ ρ') :
    r _ (du ρ') = r _ ρ := by
  have a := good_reidx (Fintype.equivFin ι).symm g'
  rw [P.dual _ _ _ g' g (dual_symm d), ← P.rx (Fintype.equivFin ι).symm g',
    ← P.dual _ _ (th _) a (good_reidx _ (good_dual₂ a)) (K x _ _ _ a ⟨.refl _ _, fun _ _ => rfl⟩), th, P.rx _ (good_dual₂ a), du_reidx_comm,
    P.rx _ (good_dual₂ g')]

theorem reverse : SubquotientOfInducedParameters r φ L → SubquotientOfInducedParameters r φ L.reverse := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, s⟩
  choose π' g' d' using fun i => exists_dual (d i)
  obtain ⟨ρ', a, b, c⟩ := AdmissibleField.DualSubquotientProduct.sq_dual d g' d' g s
  refine ⟨n, th ρ', rv β, rπ π', good_reidx _ (good_dual₂ a), (P.rx _ (good_dual₂ a)).trans (reciprocity_dual_eq_of_isDual P K g a b),
    ⟨fun k => good_reidx _ (good_dual₂ (g' _)), ?_⟩, subQ_th c⟩
  simp only [rπ, P.rx _ (good_dual₂ (g' _)), reciprocity_dual_eq_of_isDual P K (d _) (g' _) (d' _)]
  refine List.ext_getElem (by simp [rv]) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  exact congrArg (fun k => r _ (π k)) (Fin.ext (by simp; omega))

theorem perm (h : L.Perm L') : ∀ A, SubquotientOfInducedParameters r φ (A ++ L) → SubquotientOfInducedParameters r φ (A ++ L') := by
  induction h with
  | nil => exact fun _ => id
  | cons a _ ih => exact fun A e => by simpa using ih (A ++ [a]) (by simpa using e)
  | swap a b l =>
    intro A e
    obtain ⟨ψ, c, d⟩ := grp P (φ := φ) (A := A) (M := [b, a]) (B := l) (by simpa using e) (by simp)
    simpa using ins P d (reverse P K c)
  | trans _ _ ih ih' => exact fun A e => ih' A (ih A e)

variable (W : AutomorphicRepresentationsGL.WeilGroupTheorems) {ψ : AddChar x.K Circle} (G : GoodPsi x ψ)
include W G

omit K in
theorem merge {l : List (Sg x)} (u : Unlinked (ml l)) (ne : ml l ≠ 0) (h : SubquotientOfInducedParameters r φ (A ++ l.map s1 ++ B)) : SubquotientOfInducedParameters r φ (A ++ ml l :: B) := by
  obtain ⟨α, a, b⟩ := grp P h (by rintro z; rw [List.map_eq_nil_iff.1 z] at ne; exact ne rfl)
  rwa [a.eq W P G u ((GP_iff_unlinked W P G).2 u)] at b

theorem chain (h : Relation.ReflTransGen Step φ φ') : ∀ l : List (Sg x), φ = ml l → SubquotientOfInducedParameters r φ' (l.map s1) := by
  have pm : ∀ {l l' : List (Sg x)}, ml l = ml l' → SubquotientOfInducedParameters r φ' (l.map s1) → SubquotientOfInducedParameters r φ' (l'.map s1) := fun e =>
    perm P K ((Multiset.coe_eq_coe.1 e).map _) []
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨l, rfl, h⟩ := sorted φ'
    exact fun l' e => pm e (langlands_embedsInInduced_of_pairwise_not_precedes W P (h.imp fun h k => (prec_lt k).not_ge h)).sq
  | head s _ ih =>
    obtain ⟨c, d, u, t, -, hu, e, rfl, rfl⟩ := s
    obtain ⟨u, rfl, -⟩ := sorted u
    obtain ⟨t, rfl, -⟩ := sorted t
    obtain ⟨α, a, b⟩ := exists_isGenericParameter_subquotient P G (dims W [c, d]) (List.forall_mem_map.2 fun a _ => isGenericParameter_segment W P G a)
    obtain rfl := isGenericParameter_eq_of_cuspidalSupport_eq W P G a ((GP_iff_unlinked W P G).2 hu) (by rw [b.supp W P, ← sup_list, sum_s1, e])
    have := merge P W G (φ := φ') (A := []) (B := t.map s1) hu (fun z => by
      have := sup_ne (φ := ml [c, d]) (by simp)
      rw [← e, z] at this; simp [sup] at this) (by simpa using ih (u ++ t) rfl)
    exact fun l e => pm (l := [c, d] ++ t) e (by simpa using ins P this b)

theorem main (u : ∀ a ∈ L, Unlinked a ∧ a ≠ 0) (h : Relation.ReflTransGen Step L.sum φ) : SubquotientOfInducedParameters r φ L := by
  have : ∃ l : List (Sg x), L.sum = ml l ∧ ∀ A, SubquotientOfInducedParameters r φ (A ++ l.map s1) → SubquotientOfInducedParameters r φ (A ++ L) := by
    clear h
    induction L with
    | nil => exact ⟨[], rfl, fun _ => id⟩
    | cons a L ih =>
      obtain ⟨l, e, k⟩ := ih fun b hb => u b (by simp [hb])
      obtain ⟨a, rfl, -⟩ := sorted a
      have ua := u (ml a) (by simp)
      exact ⟨a ++ l, by rw [List.sum_cons, e]; rfl, fun A s => merge P W G ua.1 ua.2 (k _ (by simpa using s))⟩
  obtain ⟨l, e, k⟩ := this
  exact k [] (chain P K W G h l e)

end SectionsAndComplements.Close.Gs.ZelevinskyInduction
