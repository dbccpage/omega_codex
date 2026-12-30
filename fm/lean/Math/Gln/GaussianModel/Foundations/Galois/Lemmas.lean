import Gln.GaussianModel.Foundations.Galois.Correspondence

namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {K N : SubField Ω}

theorem GalExt.facts {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (E : GalExt K N G)
    (rich : K.Rich) : E.Facts where
  intermediate := E.intermediate rich
  subgroup := E.subgroup
  quotient := E.quotient
  extend := E.isGaloisExt.extend rich
  conjugate := E.conjugate_point
  approximate := E.approximate
  swaps := E.isGaloisExt.swaps
  tame x o e0 := by
    obtain ⟨X, rfl⟩ := N.exists_incl x
    obtain ⟨A, t, o, d⟩ := E.action.exists_tame (N.incl.on_iff.1 o) e0
    refine ⟨N.incl A, N.incl_mem A, N.incl.on o, by simpa, fun η h0 => ?_⟩
    obtain ⟨O, m, r⟩ := t.exists_nhds h0
    exact ⟨N.incl (E.action.span O A), N.incl_mem _, N.incl.on (E.action.on_span o), by simpa,
      mem_of_superset m fun g m => by simpa [← incl_action] using E.action.le_span m⟩
  near_fixed x h := by
    obtain ⟨X, rfl⟩ := N.exists_incl x
    simp only [← incl_action, Emb.dist_eq] at h
    obtain ⟨Y, y, d⟩ := E.action.near_fixed h
    exact ⟨N.incl Y, E.fixed_action.le y, by simpa⟩
  primitive lie := let ⟨ι, _, X, _, h⟩ := E.faithful_action.exists_primitive lie; ⟨ι, _, N.incl X, N.incl_mem X, by simpa [← incl_action]⟩
  flow α h := by
    have m t ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : K X) := (h ι X x).1 t
    replace h {ι : Type} [Finite ι] (X : K.lin.Sub ι) := (h ι _ (K.incl_mem X)).2
    obtain ⟨i, e⟩ := N.incl.exists_lift K.incl fun _ _ X => N.range_incl.ge (E.le (K.incl_mem X))
    have q {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : K X) : N.toLin X = i (K.toLin X) := N.incl.eq_iff.1 (by rw [e, K.incl_toLin x, N.incl_toLin (E.le x)])
    obtain ⟨β, ext, c⟩ := E.action.exists_flow E.faithful_action (E.rich_action_fixed rich) (i := i)
      (E.fixed_action.trans (SubField.ext fun _ _ X => ⟨fun x => ⟨_, trivial, (q x).symm.trans (N.toLin_incl X)⟩, fun ⟨_, _, x⟩ => by simp [← x, e]⟩))
      ⟨fun t => (K.toLin.comp (α t.toAdd) (m _)).toSitedFieldEmbedding, fun X => by simp [(h X).1], fun s t X => by simp [(h X).2.1, m],
        fun X => K.toLin.continuous (fun _ => m _ (K.incl_mem X)) ((h X).2.2.comp continuous_toAdd)⟩
    exact ⟨fun t => (N.incl.comp (β (.ofAdd t))).compPartialFieldEmb N.toLin, fun t X x => by simp [q x, ext, e, x, m], fun x => ⟨by simp, by simp [x],
      by simp [β.mul_apply], N.incl.continuous.comp ((β.continuous _).comp continuous_ofAdd), fun t g => by
        obtain ⟨X, rfl⟩ := N.exists_incl x; simp [← incl_action, c]⟩⟩

theorem splitting (j : SitedFieldEmbedding Ω Ω') (K' : SubField Ω') {T : Type} [Fintype T] {I : Type*} {ι : I → Type} [∀ i, Finite (ι i)] (A : ∀ i, T → Ω.Sub (ι i))
    (pack : K'.HasPackings) (e : K'.preimage j = K) (r : ∀ i t t', rk (A i t) = rk (A i t'))
    (h : ∀ i, ∃ (Q : T → Ω'.Sub Unit) (S : Set Site), Finset.univ.sup Q = ⊤ ∧ ∑ t, rk (Q t) = 1 ∧
      (∀ t, Q t ≠ ⊥ ∧ On S (Q t) ∧ On Sᶜ (A i t)) ∧ K' (Finset.univ.sup fun t => j (A i t) ⊓ (Q t).pow (ι i))) :
    IsGaloisExt K (K ⊔ ⨆ i, ⨆ t, .single (A i t)) := e ▸ isGaloisExt_of_roots j pack A fun i => by
  obtain ⟨Q, S, top, sum, h, k⟩ := h i
  let _ : TopologicalSpace T := ⊥; have : DiscreteTopology T := ⟨rfl⟩; let _ : MeasurableSpace T := ⊤
  obtain ⟨u, full, e⟩ := exists_finite_label Q top sum fun t => (h t).1
  have o : u.In (On S) := Label.in_of_finite fun t => e t ▸ (h t).2.1
  have a t := j.on (h t).2.2
  exact ⟨⟨u, full⟩, _, continuous_of_discreteTopology, by simpa using r i,
    .of_hasIntegral o a (Label.hasIntegral_finite fun t V => .symm ⟨S, o V, a t⟩) (by simpa only [e]), rfl⟩

end GaussianFoundations.Galois
