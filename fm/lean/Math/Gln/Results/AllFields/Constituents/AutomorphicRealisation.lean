import Gln.Results.AllFields.NonSemisimple.IwahoriFixedVectors
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false

open NumberField Matrix Filter
open scoped Classical

namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf LocalFieldModel)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry AutomorphicRepComparison
open SymmetricPowerDeduction.Loc (sup)

theorem along {x : LF} (M : LocalFieldModel x) {y : WeilDeligneTheory.Pt} (h : M.pt = y) {n : ℕ} {U V : LocalCorrespondence.WD x n} {p q : WeilDeligneTheory.Par y} (a : h ▸ M.par U = p) (b : h ▸ M.par V = q) :
    (Below (M.par U) (M.par V) → Below p q) ∧ (sup p = sup q → U.tr = V.tr) := by
  subst h a b
  exact ⟨id, (tr_iff M).2⟩

theorem st_realise (order : St_order) (sub : St_subquotient) (con : St_constituent) : St_realise := by
  rintro a ε rec L F _ _ r ψ φ ⟨s, m, σ, y, rfl, -, hψ, -, anti, -⟩ inf ae below
  have K := Model.inputs.auxiliaryHypotheses₂
  obtain ⟨k, hk, t, e, π', π, C⟩ := Iso.exists_ctx₂ Model.inputs.models (tLc K) (FormalSumTransport.main K (tLc K)) L hψ.1
  have hm i : 0 < m i := (C.lk i).cusp.1
  have hex i : HasDeterminantExponent (π i) (y i) := ((K.of F (m i) (e _) (C.isE _) (hm i) (σ i) (π i) (C.of i)).2.2.2.1 (y i)).1 (hψ.2 i)
  choose τ hτ using fun v => L.2.2.surj (lf v) _ (φ.fin v)
  have ex v := (K.df.ex k F t v (∑ i, m i)).2
  obtain ⟨U₀, U₁, hI, le, l₁, l₂, hq⟩ := con K.sch F s m hm π y hex anti (eventually_cofinite.1 ae).toFinset (fun v => (τ v).rp) fun v _ => by
    obtain ⟨⟨c, hc⟩, hr⟩ := K.gm.1 a ε rec L k F t v
    obtain ⟨M, h, o⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F t v
    have g := (K.gm.2.2 (lf v) _).2 (τ v)
    exact ⟨g, sub K.sch F s m hm π v _ g k t π' c C.cj hc ((order _ _ _).2
      ((along M h (C.par.1 v M h o) ((((ex v _).2 _ (hr c _ (τ v) hc)).2.2 _).2 (hτ v) M h o)).1 (below v M))).1⟩
  obtain ⟨W, V, hR, hIso⟩ := (IsobaricSumTheory.a2I F s m π hm).1 U₀ U₁ hI fun f hf => ((InducedModule.ind0 F s m hm π).1 f).1 (le hf)
  have H2 := K.e2 K.e0 F (∑ i, m i) (e _) (C.isE _)
  obtain ⟨P, hW, hV⟩ := Up.rep_of (fun φ => (K.e1 K.e0 F (∑ i, m i) (e _) (C.isE _) φ).2.1) (H2.2 W V).2.1 hR
  have HP := (H2.2 W V).2.2 P hW hV
  have move := isoP F _ U₀ U₁ W V hI hIso
  refine ⟨P, fun v => ?_, fun j => K.di.std K.e0 K.e2 k F t _ (e _) P W V _ _ _ j (φ.inf j) (C.isE _) hW hV (Iso.matchI_famS_of_ctx K C)
    ((((K.di.ex k F j _ _ _ (Iso.real_iff t j)).2 _ (C.par.2 j)).1 _).2 (inf j)) (move.2 _ _ _ (hq _))⟩
  by_cases i : (ψ.fin v).Iso (φ.fin v)
  · obtain ⟨ρ, g, l, q⟩ := l₂ v (by simpa using i)
    obtain ⟨⟨c, hc⟩, hr⟩ := K.gm.1 a ε rec L k F t v
    obtain ⟨u, rfl⟩ := (K.gm.2.2 (lf v) _).1 ρ g
    have p := hr c _ u hc
    rw [(((InducedModule.locQ K.sch F s m hm π v).2 y hex anti).1 _ g q).2 k t π' c C.cj hc] at p
    exact ⟨u, (HP.1 v _ _).2 (move.1 v _ _ l), iso_trans ((((ex v _).2 _ p).2.2 _).1 (C.par.1 v)) i⟩
  · exact ⟨τ v, (HP.1 v _ _).2 (move.1 v _ _ (l₁ v (by simpa using i))), hτ v⟩

theorem st_support : St_support := fun a ε rec L F _ _ s m σ => by
  obtain ⟨k, _, ⟨t⟩⟩ := Field.exists_model F Field.inputs
  have f := Field.forms Field.inputs L t
  have has (c : ∀ i, (σ i).Cuspidal) : ∃ A, AutomorphicTensorProduct.rank A = ∑ i, m i ∧ ∀ ψ : Fam F (∑ i, m i), ψ.Sum rec σ ↔ Model.Has t ψ A := by
    choose π hπ using fun i => ((f.bijection _).2 (σ i) (c i)).exists
    exact ⟨_, Model.rank_sum fun i => AutomorphicTensorProduct.cf (π i) (c i).1, fun ψ => f.sums s m (fun i => (c i).1) π σ _ ψ hπ⟩
  refine ⟨fun c => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨A, e, h⟩ := has c
    exact (Field.exists_family Field.inputs L t e).imp fun ψ => (h ψ).2
  obtain ⟨A, -, h⟩ := has fun i => hψ.elim fun _ h => (h.1 i).1
  have iso := (f.isobaric _ ψ).2.1.2 ⟨A, (h ψ).1 hψ⟩
  refine ⟨iso, fun ψ' i => (h ψ').2 (((f.unique _ ψ A ((h ψ).1 hψ)).2.1 ψ').2 i), fun P φ hc hP => ?_⟩
  suffices tr : ∀ v, (φ.fin v).tr = (ψ.fin v).tr by
    obtain ⟨Q, hQ⟩ := exists_rep iso
    exact ⟨tr, ((unr_ae L hP).and (unr_ae L hQ)).mono fun v u => iso_of_unr u.1 u.2 (tr v)⟩
  intro v
  have K := Model.inputs.auxiliaryHypotheses₂
  obtain ⟨k, hk, t, e, π', π, C⟩ := Iso.exists_ctx₂ Model.inputs.models (tLc K) (FormalSumTransport.main K (tLc K)) L hψ
  have hm i : 0 < m i := (C.lk i).cusp.1
  have hind := K.e3 K.e0 K.e1 F s m e C.isE σ π fun i => (K.of F (m i) (e _) (C.isE _) (hm i) (σ i) (π i) (C.of i)).2.1
  have H2 := K.e2 K.e0 F (∑ i, m i) (e _) (C.isE _)
  obtain ⟨X₀, X₁, hJ, hf, hiso⟩ := hc
  obtain ⟨U₀, rfl⟩ := H2.1 X₀
  obtain ⟨U₁, rfl⟩ := H2.1 X₁
  obtain ⟨W, hW⟩ := H2.1 P.W
  obtain ⟨V, hV⟩ := H2.1 P.V
  have HP := (H2.2 W V).2.2 P hW hV
  have hI := (H2.2 U₀ U₁).2.1.1 hJ
  obtain ⟨ρ, g, l, p⟩ := InducedModule.lSup K.sch F s m π U₀ U₁ hm hI (fun f h => (hind f).1 (hf _ (Up.mem_pullbackSubmodule_iff.2 ⟨f, h, rfl⟩))) v
  obtain ⟨⟨c, hc⟩, hr⟩ := K.gm.1 a ε rec L k F t v
  obtain ⟨u, rfl⟩ := (K.gm.2.2 (lf v) _).1 ρ g
  obtain ⟨M, h, o⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F t v
  rw [← iso_tr (rec_loc L hP ((HP.1 v _ _).2 ((isoP F _ U₀ U₁ W V hI ((HP.2.2.2.1 U₀ U₁).1 hiso)).1 v _ _ l)))]
  exact (along M h (hr c _ u hc M h o) (C.par.1 v M h o)).2 (p k t π' c C.cj hc)

end SectionsAndComplements.Close.Gs
