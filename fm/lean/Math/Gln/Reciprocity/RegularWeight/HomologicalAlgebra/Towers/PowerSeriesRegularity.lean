import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Incomparability
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace CoefficientMapsDetectZero
open LimitMapLinearity

theorem mkSum {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j k : ℕ) (a : LinearMap.ker (C.d j)) (b : Fin k → LinearMap.ker (C.d j))
    (c : Fin k → S) (h : a.1 = ∑ l, c l • (b l).1) :
    (Submodule.Quotient.mk a : C.H j) = ∑ l, c l • (Submodule.Quotient.mk (b l) : C.H j) := by
  have : a = ∑ l, c l • b l := Subtype.ext (by rw [h, Submodule.coe_sum]; simp only [Submodule.coe_smul])
  rw [this]
  have := map_sum (Submodule.mkQ ((C.B j).submoduleOf (LinearMap.ker (C.d j)))) (fun l => c l • b l) Finset.univ
  simpa only [Submodule.mkQ_apply, map_smul, Submodule.Quotient.mk_smul] using this

theorem cycEq {S S' : Type} [CommRing S] [CommRing S'] {C : NonnegCochainComplex S'} {C' : NonnegCochainComplex S} (f : ∀ j, C.X j →+ C'.X j)
    (hf : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)) (j : ℕ) (v : C.X j) (hv : C.d j v = 0) : C'.d j (f j v) = 0 := by
  rw [← hf, hv, map_zero]

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R}
  {Y : ∀ n, R n}

theorem eq_zero_of_forall_limMap_coeff_eq_zero (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) (x : T.L U j) (h : ∀ l, limMap U (P.e l) j x = 0) : x = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  show x.1 i = 0
  obtain ⟨k, i', hi, hl, hev⟩ := P.sum i
  have hz : ∀ l : Fin k, upMapA U (P.e l) (P.ι.h.σ i) j (upH U (fun n => T.tr n (hl l l.2)) j (x.1 i')) = 0 := fun l => by
    rw [x.2 _ _ (hl l l.2)]
    exact congrArg (fun y : T₀.L U j => y.1 (P.ι.h.σ i)) (h l)
  rw [← x.2 _ _ hi]
  generalize x.1 i' = a at hz ⊢
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ l : Fin k,
        cohMap (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (v n)) = 0 :=
      Filter.eventually_all.2 fun l => (ultraproduct_mk_eq_zero_iff_eventually (U := U) (H := R)
        (fun n => cohMap (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (v n)))).1 (hz l)
    refine (ultraproduct_mk_eq_zero_iff_eventually (U := U) (H := R) (fun n => hm (T.tr n hi) j (v n))).2 ?_
    filter_upwards [hev, hall] with n hn ha
    generalize v n = b at ha ⊢
    induction b using Submodule.Quotient.induction_on with
    | H w =>
      have mem : ∀ l : Fin k, (P.ι.h.f n i).f j (((P.e l).h.f n (P.ι.h.σ i)).f j ((T.tr n (hl l l.2)).f j w.1)) ∈
          LinearMap.ker ((T.X n i).d j) := fun l =>
        cycEq (fun j => ((P.ι.h.f n i).f j).toAddMonoidHom) (fun j v => (P.ι.h.f n i).comm j v) j _
          (cycEq (fun j => (((P.e l).h.f n (P.ι.h.σ i)).f j).toAddMonoidHom) (fun j v => ((P.e l).h.f n _).comm j v) j _
            (cycEq (fun j => ((T.tr n (hl l l.2)).f j).toAddMonoidHom) (fun j v => (T.tr n (hl l l.2)).comm j v) j _ w.2))
      have m0 : (T.tr n hi).f j w.1 ∈ LinearMap.ker ((T.X n i).d j) :=
        cycEq (fun j => ((T.tr n hi).f j).toAddMonoidHom) (fun j v => (T.tr n hi).comm j v) j _ w.2
      show (Submodule.Quotient.mk (⟨(T.tr n hi).f j w.1, m0⟩ : LinearMap.ker ((T.X n i).d j)) : (T.X n i).H j) = 0
      rw [mkSum _ j k _ (fun l => ⟨_, mem l⟩) (fun l => Y n ^ (l : ℕ)) (hn j w.1).2]
      refine Finset.sum_eq_zero fun l _ => ?_
      have e1 : (Submodule.Quotient.mk (⟨_, mem l⟩ : LinearMap.ker ((T.X n i).d j)) : (T.X n i).H j) =
          cohMap P.ι n i j (cohMap (P.e l) n (P.ι.h.σ i) j (hm (T.tr n (hl l l.2)) j (Submodule.Quotient.mk w))) := rfl
      rw [e1, ha l, map_zero]
      exact smul_zero _
end CoefficientMapsDetectZero
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DivisibleModuloTorsion
open LimitMapLinearity

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {O : Type} [CommRing O] (α : O →+* ∀ n, R n) (ϖ : O)
  (T₀ : ComplexTower₂ R) (q : ℕ)

def DivTor : Submodule (∀ n, R n) (T₀.L U q) where
  carrier := {z | ∀ k : ℕ, ∃ τ y : T₀.L U q, (∃ k' : ℕ, α ϖ ^ k' • τ = 0) ∧ z = τ + α ϖ ^ k • y}
  add_mem' := by
    rintro z z' hz hz' k
    obtain ⟨τ, y, ⟨k1, h1⟩, rfl⟩ := hz k
    obtain ⟨τ', y', ⟨k2, h2⟩, rfl⟩ := hz' k
    refine ⟨τ + τ', y + y', ⟨k1 + k2, ?_⟩, by rw [smul_add]; abel⟩
    have e1 : α ϖ ^ (k1 + k2) • τ = 0 := by rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
    have e2 : α ϖ ^ (k1 + k2) • τ' = 0 := by rw [pow_add, mul_smul, h2, smul_zero]
    rw [smul_add, e1, e2, add_zero]
  zero_mem' := fun k => ⟨0, 0, ⟨0, by simp⟩, by simp⟩
  smul_mem' := by
    rintro c z hz k
    obtain ⟨τ, y, ⟨k1, h1⟩, rfl⟩ := hz k
    exact ⟨c • τ, c • y, ⟨k1, by rw [smul_comm, h1, smul_zero]⟩, by rw [smul_add, smul_comm c (α ϖ ^ k) y]⟩

variable {U α ϖ T₀ q}

theorem mem_divTor_of_smul_mem (w : T₀.L U q) (hw : α ϖ • w ∈ DivTor U α ϖ T₀ q) : w ∈ DivTor U α ϖ T₀ q := by
  intro k
  obtain ⟨τ, y, ⟨k1, h1⟩, he⟩ := hw (k + 1)
  refine ⟨w - α ϖ ^ k • y, y, ⟨k1 + 1, ?_⟩, by abel⟩
  have e1 : α ϖ • (w - α ϖ ^ k • y) = τ := by rw [smul_sub, he, smul_smul, ← pow_succ']; abel
  rw [pow_succ, mul_smul, e1, h1]

theorem mem_divTor_of_forall_sub_pow_smul_mem (w : T₀.L U q) (hw : ∀ k : ℕ, ∃ w', w - α ϖ ^ k • w' ∈ DivTor U α ϖ T₀ q) : w ∈ DivTor U α ϖ T₀ q := by
  intro k
  obtain ⟨w', hw'⟩ := hw k
  obtain ⟨τ, y, hτ, he⟩ := hw' k
  exact ⟨τ, y + w', hτ, by rw [smul_add, ← add_assoc, ← he]; abel⟩

theorem smul_eq_zero_of_mem_divTor (hNil : T₀.Nil U (α ϖ)) (g : ∀ n, R n)
    (hgt : ∀ (x : T₀.L U q) (k : ℕ), α ϖ ^ k • x = 0 → g • x = 0) (z : T₀.L U q) (hz : z ∈ DivTor U α ϖ T₀ q) :
    g • z = 0 := by
  apply LimitAdicSeparated.lim_sep T₀ q (α ϖ) hNil
  intro k
  obtain ⟨τ, y, ⟨k1, h1⟩, he⟩ := hz k
  refine ⟨g • y, ?_⟩
  rw [he, smul_add, hgt τ k1 h1, zero_add, smul_comm]

end

theorem regTw : T.RegTw := by
  intro hJ _ _ R _ U O _ _ _ _ α R₀ T T₀ Y t g ϖ v a h q hP hϖ hha _ _ hNil hsub hgt hcomp x hx
  obtain ⟨P⟩ := hP
  have hR0l : ∀ n, α (ϖ ^ h * v) n ∈ R₀ n := fun n => (hsub n).2.2 _
  have hR0t : ∀ n, t n ∈ R₀ n := fun n => (hsub n).1
  have hR0g : ∀ n, g n ∈ R₀ n := fun n => (hsub n).2.1
  have htx : t • x = α (ϖ ^ h * v) • x + α (ϖ ^ h * v) • (Y • x) := by
    have e0 := hx
    rw [sub_smul, sub_eq_zero, mul_smul, add_smul, one_smul, smul_add] at e0
    exact e0
  have hY0 : ∀ z : T₀.L U q, Y • z = 0 := LimitAdicSeparated.lim_kill T₀ q Y P.zero
  have hE0Y : limMap U (P.e 0) q (Y • x) = 0 := by
    rw [LimitCoefficientSurjective.first, LinearMap.map_smul, hY0]
  have hc0 : t • limMap U (P.e 0) q x = α (ϖ ^ h * v) • limMap U (P.e 0) q x := by
    rw [← limMap_smul (P.e 0) q t hR0t, htx, limMap_add, limMap_smul _ _ _ hR0l, limMap_smul _ _ _ hR0l, hE0Y, smul_zero, add_zero]
  have hcl : ∀ l, t • limMap U (P.e (l + 1)) q x =
      α (ϖ ^ h * v) • (limMap U (P.e (l + 1)) q x + limMap U (P.e l) q x) := by
    intro l
    rw [← limMap_smul (P.e (l + 1)) q t hR0t, htx, limMap_add, limMap_smul _ _ _ hR0l, limMap_smul _ _ _ hR0l, LimitCoefficientSurjective.shift,
      ← smul_add]
  obtain ⟨r, yy, hyy⟩ := hcomp
  let D := DivTor U α ϖ T₀ q
  letI : Module O (T₀.L U q ⧸ D) := Module.compHom (T₀.L U q ⧸ D) α
  have hsm : ∀ (o : O) (z : T₀.L U q ⧸ D), o • z = α o • z := fun _ _ => rfl
  let tQ : (T₀.L U q ⧸ D) →ₗ[O] (T₀.L U q ⧸ D) :=
    { toFun := fun z => t • z
      map_add' := fun z z' => smul_add t z z'
      map_smul' := fun o z => by
        simp only [hsm, RingHom.id_apply]
        exact smul_comm t (α o) z }
  have htQ : ∀ w : T₀.L U q, tQ (Submodule.Quotient.mk w) = Submodule.Quotient.mk (t • w) := fun w =>
    (Submodule.Quotient.mk_smul D t w).symm
  have htf : ∀ z : T₀.L U q ⧸ D, ϖ • z = 0 → z = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective D z
    rw [hsm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hz
    exact (Submodule.Quotient.mk_eq_zero D).mpr (mem_divTor_of_smul_mem w hz)
  have hsepQ : ∀ z : T₀.L U q ⧸ D, (∀ k : ℕ, ∃ z', z = ϖ ^ k • z') → z = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective D z
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    apply mem_divTor_of_forall_sub_pow_smul_mem
    intro k
    obtain ⟨z', hz'⟩ := hz k
    obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective D z'
    refine ⟨w', ?_⟩
    rw [hsm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, map_pow] at hz'
    exact hz'
  have hcompQ : ∀ z : T₀.L U q ⧸ D, ∃ (c : Fin r → O) (z' : T₀.L U q ⧸ D),
      tQ z = ∑ k, c k • (Submodule.Quotient.mk (yy k) : T₀.L U q ⧸ D) + ϖ ^ a • z' := by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective D z
    obtain ⟨c, w', hw⟩ := hyy w
    refine ⟨c, Submodule.Quotient.mk w', ?_⟩
    rw [htQ, hw, ← Submodule.mkQ_apply, map_add, map_sum]
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, hsm, map_pow]
  let mQ : ℕ → T₀.L U q ⧸ D := fun l => Submodule.Quotient.mk (limMap U (P.e l) q x)
  have h0Q : tQ (mQ 0) = (ϖ ^ h * v) • mQ 0 := by
    show tQ (Submodule.Quotient.mk _) = α (ϖ ^ h * v) • Submodule.Quotient.mk _
    rw [htQ, hc0, Submodule.Quotient.mk_smul]
  have hlQ : ∀ l, tQ (mQ (l + 1)) = (ϖ ^ h * v) • (mQ (l + 1) + mQ l) := by
    intro l
    show tQ (Submodule.Quotient.mk _) = α (ϖ ^ h * v) • (Submodule.Quotient.mk _ + Submodule.Quotient.mk _)
    rw [htQ, hcl l, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  have hall : ∀ s, mQ s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      have e3 := hJ O (T₀.L U q ⧸ D) ϖ v a h r tQ (fun k => Submodule.Quotient.mk (yy k)) (fun l => mQ (l + s))
        hϖ hha htf hsepQ hcompQ (by
          cases s with
          | zero => simpa using h0Q
          | succ s =>
            show tQ (mQ (0 + (s + 1))) = (ϖ ^ h * v) • mQ (0 + (s + 1))
            rw [zero_add, hlQ s, ih s (Nat.lt_succ_self s), add_zero])
        (fun l => by
          show tQ (mQ (l + 1 + s)) = (ϖ ^ h * v) • (mQ (l + 1 + s) + mQ (l + s))
          rw [show l + 1 + s = (l + s) + 1 by omega, hlQ (l + s)])
      simpa using e3
  apply CoefficientMapsDetectZero.eq_zero_of_forall_limMap_coeff_eq_zero P q (g • x)
  intro l
  rw [limMap_smul _ _ _ hR0g]
  exact smul_eq_zero_of_mem_divTor hNil g hgt _ ((Submodule.Quotient.mk_eq_zero D).mp (hall l))

end DivisibleModuloTorsion
end Classicality
end
end
section

namespace Classicality

theorem jordan_statement_holds : Classicality.T.NoInfiniteJordanChain := JordanStatementProof.noInfiniteJordanChain_holds

theorem regTw_holds : Classicality.T.RegTw := DivisibleModuloTorsion.regTw

end Classicality

end
