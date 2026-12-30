import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

namespace MainClauses.IntegralRep
open Matrix Polynomial Module

namespace CharpolyAlongFlags
variable {k L M N : Type} [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]
  [AddCommGroup M] [Module k M] [FiniteDimensional k M] [AddCommGroup N] [Module k N] [FiniteDimensional k N]

theorem charpoly_of_equiv (e : M ≃ₗ[k] N) (f : End k M) (g : End k N) (h : ∀ x, e (f x) = g (e x)) : f.charpoly = g.charpoly := by
  rw [← e.charpoly_conj f]
  congr 1
  ext x
  simp [h]

theorem charpoly_eq_restrict_mul (W : Submodule k M) (f : End k M) (h : W ≤ W.comap f) :
    f.charpoly = (f.restrict (p := W) (q := W) h).charpoly * (W.mapQ W f h).charpoly := by
  let bW := finBasis k W
  let bQ := finBasis k (M ⧸ W)
  let b := bW.sumQuot bQ
  suffices H : LinearMap.toMatrix b b f = fromBlocks (LinearMap.toMatrix bW bW (f.restrict h)) (LinearMap.toMatrix b b f).toBlocks₁₂ 0
      (LinearMap.toMatrix bQ bQ (W.mapQ W f h)) by
    rw [← f.charpoly_toMatrix b, H, charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  ext (i | i) (j | j)
  · simp only [b, Basis.sumQuot_inl, fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
    apply Basis.sumQuot_repr_inl_of_mem
  · rfl
  · rw [LinearMap.toMatrix_apply, Basis.sumQuot_inl]
    exact Basis.sumQuot_repr_inr_of_mem bW bQ (f (bW j)) (h (bW j).2) i
  · simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr, fromBlocks_apply₂₂, b]
    rw [← Basis.sumQuot_inr bW bQ j]
    rfl

theorem charpoly_of_exact (f : End k L) (g : End k M) (h : End k N) (i : L →ₗ[k] M) (p : M →ₗ[k] N) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hip : LinearMap.range i = LinearMap.ker p) (hf : ∀ x, i (f x) = g (i x)) (hh : ∀ x, p (g x) = h (p x)) :
    g.charpoly = f.charpoly * h.charpoly := by
  have hW : LinearMap.ker p ≤ (LinearMap.ker p).comap g := fun x hx => by simp [hh, LinearMap.mem_ker.1 hx]
  rw [charpoly_eq_restrict_mul _ g hW]
  congr 1
  · exact (charpoly_of_equiv ((LinearEquiv.ofInjective i hi).trans (.ofEq _ _ hip)) f (g.restrict hW) fun x => Subtype.ext (hf x)).symm
  · refine charpoly_of_equiv (p.quotKerEquivOfSurjective hp) _ _ ?_
    rintro ⟨x⟩
    exact hh x

theorem surjective_domRestrict {n d : ℕ} {V : Submodule k (Fin n → k)} {π : (Fin n → k) →ₗ[k] (Fin d → k)} (h : V.map π = ⊤) :
    Function.Surjective (π.domRestrict V) := by
  rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict, h]

variable {G : Type} [Group G] {n d : ℕ}

def linear (ρ : G →* Mat n k) : Representation k G (Fin n → k) where
  toFun g := (ρ g).mulVecLin
  map_one' := by rw [map_one, mulVecLin_one]; rfl
  map_mul' g h := by rw [map_mul, mulVecLin_mul]; rfl

def Divides (U : Representation k G N) (R : Representation k G M) : Prop :=
  ∃ (L : Type) (_ : AddCommGroup L) (_ : Module k L) (_ : FiniteDimensional k L) (S : Representation k G L),
    ∀ g, (R g).charpoly = (U g).charpoly * (S g).charpoly

theorem divides_of_injective (U : Representation k G N) (R : Representation k G M) (i : N →ₗ[k] M) (hi : Function.Injective i)
    (hc : ∀ g x, i (U g x) = R g (i x)) : Divides U R := by
  let V := LinearMap.range i
  have hs (g) : V ≤ V.comap (R g) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hc g x⟩
  exact ⟨M ⧸ V, inferInstance, inferInstance, inferInstance, R.quotient V hs, fun g =>
    charpoly_of_exact _ _ _ i V.mkQ hi V.mkQ_surjective V.ker_mkQ.symm (hc g) fun _ => rfl⟩

theorem divides_of_surjective (U : Representation k G N) (R : Representation k G M) (p : M →ₗ[k] N) (hp : Function.Surjective p)
    (hc : ∀ g x, p (R g x) = U g (p x)) : Divides U R := by
  let V := LinearMap.ker p
  have hs (g) : V ≤ V.comap (R g) := fun x hx => (hc g x).trans (by rw [LinearMap.mem_ker.1 hx, map_zero])
  refine ⟨V, inferInstance, inferInstance, inferInstance, R.subrepresentation V hs, fun g => ?_⟩
  rw [mul_comm]
  exact charpoly_of_exact _ _ _ V.subtype p V.injective_subtype hp V.range_subtype (fun _ => rfl) (hc g)

theorem Divides.trans {T : Representation k G L} {U : Representation k G N} {R : Representation k G M} (h : Divides T U)
    (h' : Divides U R) : Divides T R := by
  obtain ⟨W, _, _, _, S, h⟩ := h
  obtain ⟨W', _, _, _, S', h'⟩ := h'
  refine ⟨W × W', inferInstance, inferInstance, inferInstance, S.prod S', fun g => ?_⟩
  have H : (S.prod S' g).charpoly = (S g).charpoly * (S' g).charpoly := LinearMap.charpoly_prodMap (S g) (S' g)
  rw [H, h', h, mul_assoc]

theorem Divides.summand {ρ : G →* Mat n k} {U : G →* Mat d k} (h : Divides (linear U) (linear ρ)) :
    ∃ (e : ℕ) (B : G →* Mat e k), ∀ g, (ρ g).trace = (U g).trace + (B g).trace := by
  obtain ⟨M, _, _, _, R, h⟩ := h
  let b := finBasis k M
  let B : G →* Mat (finrank k M) k := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp R
  refine ⟨_, B, fun g => ?_⟩
  have hB : (B g).charpoly = (R g).charpoly := (R g).charpoly_toMatrix b
  have H : (ρ g).charpoly = (U g).charpoly * (B g).charpoly := by
    rw [hB, ← charpoly_mulVecLin, ← charpoly_mulVecLin]
    exact h g
  simp only [trace_eq_neg_charpoly_nextCoeff, H, (charpoly_monic _).nextCoeff_mul (charpoly_monic _), neg_add]

end CharpolyAlongFlags

open CharpolyAlongFlags

theorem iso_charpoly : St_iso_charpoly := by
  rintro G k _ n d ρ ρ' ⟨e, he⟩
  have hnd : n = d := by simpa using e.finrank_eq
  have hc (g) : (ρ g).charpoly = (ρ' g).charpoly := by
    simpa only [charpoly_mulVecLin] using charpoly_of_equiv e (ρ g).mulVecLin (ρ' g).mulVecLin (he g)
  refine ⟨hnd, fun g => ⟨hc g, by simp only [trace_eq_neg_charpoly_nextCoeff, hc]⟩, fun h => ⟨hnd ▸ h.1, fun V hV => ?_⟩,
    ⟨e.symm, fun g x => e.injective (by simp [he])⟩, fun c h g => ?_⟩
  · have hs : Stable ρ (V.comap e.toLinearMap) := fun g x hx => by simpa [he] using hV g _ hx
    rw [← Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective V]
    rcases h.2 _ hs with H | H <;> rw [H] <;> simp
  · refine ext_iff_mulVec.2 fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, h, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, map_smul]

theorem flag_charpoly : St_flag_charpoly := by
  intro k _ n r A V d B π h0 hlast h
  have hs : ∀ j, ∀ x ∈ V j, A.mulVecLin x ∈ V j := Fin.cases (by simp [h0]) fun i => (h i).1
  let P (j) : k[X] := (A.mulVecLin.restrict (hs j)).charpoly
  have hP0 : P 0 = 1 := by
    rw [← (LinearMap.charpoly_monic _).natDegree_eq_zero, LinearMap.charpoly_natDegree, h0, finrank_bot]
  have hPlast : P (Fin.last r) = A.charpoly := by
    rw [← charpoly_mulVecLin]
    exact charpoly_of_equiv (.ofTop _ hlast) _ _ fun _ => rfl
  have hstep (i : Fin r) : P i.succ = P i.castSucc * (B i).charpoly := by
    obtain ⟨-, honto, hcomm, hker⟩ := h i
    have hle : V i.castSucc ≤ V i.succ := hker.ge.trans inf_le_left
    rw [← charpoly_mulVecLin]
    refine charpoly_of_exact _ _ _ (Submodule.inclusion hle) ((π i).domRestrict _) (Submodule.inclusion_injective _)
      (surjective_domRestrict honto) ?_ (fun _ => rfl) fun x => hcomm x x.2
    rw [Submodule.range_inclusion, ← hker]
    ext x
    simp
  have hc : A.charpoly = ∏ i, (B i).charpoly := by
    have H := (Fin.prod_univ_castSucc P).symm.trans (Fin.prod_univ_succ P)
    simp only [hP0, hPlast, hstep, one_mul, Finset.prod_mul_distrib] at H
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => (LinearMap.charpoly_monic _).ne_zero) H
  refine ⟨hc, ?_⟩
  simp only [trace_eq_neg_charpoly_nextCoeff]
  rw [hc, Monic.nextCoeff_prod _ _ fun i _ => charpoly_monic _, Finset.sum_neg_distrib]

theorem subquotient : St_subquotient := by
  intro G k _ _ n d ρ U V π hV honto hcomm
  have hs (g) : V ≤ V.comap (linear ρ g) := hV g
  let R := (linear ρ).subrepresentation V hs
  have h₁ := divides_of_surjective (linear U) R (π.domRestrict V) (surjective_domRestrict honto) fun g x => hcomm g x x.2
  have h₂ := divides_of_injective R (linear ρ) V.subtype V.injective_subtype fun _ _ => rfl
  exact (h₁.trans h₂).summand

theorem sub : St_sub := by
  intro G k _ _ n d ρ U A hU hA hcomm
  have hc (g x) : A.mulVecLin (linear U g x) = linear ρ g (A.mulVecLin x) := by
    change A *ᵥ (U g *ᵥ x) = ρ g *ᵥ (A *ᵥ x)
    rw [mulVec_mulVec, mulVec_mulVec, hcomm]
  have hker : Stable U (LinearMap.ker A.mulVecLin) := fun g x hx => (hc g x).trans (by rw [LinearMap.mem_ker.1 hx, map_zero])
  have hi : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.1 <| (hU.2 _ hker).resolve_right fun H =>
    hA <| toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 H)
  exact (divides_of_injective (linear U) (linear ρ) A.mulVecLin hi hc).summand

end MainClauses.IntegralRep
