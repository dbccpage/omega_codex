import Gln.GaussianModel.Ramanujan.HodgeSign.ConicBundle.Smooth
import Gln.GaussianModel.Ramanujan.HodgeSign.StringDatum

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] {W : Variety k} [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M}
  {C : W.Covering Γ}

variable (C) in
theorem exists_cut (I : Ideal W.A) [W.Homog I] :
    ∃ (Y : Variety k) (_ : Y.Projective) (D : Y.Covering Γ) (f : D.Hom C) (_ : f.Onto), RingHom.ker f.ring = I :=
  ⟨W.cut I, inferInstance, _, C.hom (W.cutMap I), inferInstanceAs (W.cutMap I).Onto, Ideal.mk_ker⟩

theorem gysin_gysin {Y T : Variety k} [Y.Projective] [T.Projective] {D : Y.Covering Γ} {E : T.Covering Γ} (f : D.Hom C) (g : E.Hom D) [f.Onto]
    [g.Onto] (a b : W.G) (t : E.Test ρ) : f.gysin a (g.gysin (f.deg b) t) = todd a (todd b ((f.comp g).push t)) := by
  simp only [Hom.gysin, LinearMap.comp_apply, Hom.push_comp, map_todd f.push (f.push_twist b)]

theorem todd_swap (a b : W.G) (t : C.Test ρ) : todd a (todd b t) = todd b (todd a t) := by
  have (t : C.Test ρ) : twist b (todd a t) = todd a (twist b t) :=
    map_todd (twist b) (fun t => by rw [← Module.End.mul_apply, ← twist_add, add_comm, twist_add, Module.End.mul_apply]) t
  exact map_todd (todd a) (fun t => (this t).symm) t

theorem isDivisor_meet [IsDomain W.A] {F S T : Variety k} {DF : F.Covering Γ} {DS : S.Covering Γ} {DT : T.Covering Γ} (iF : DF.Hom C) (iS : DS.Hom C)
    (iT : DT.Hom C) (tF : DT.Hom DF) (tS : DT.Hom DS) [oF : iF.Onto] [oS : iS.Onto] [tF.Onto] [tS.Onto] {u s : W.Form}
    (kerF : RingHom.ker iF.ring = .span {u.val}) (kerS : RingHom.ker iS.ring = .span {s.val})
    (kerT : RingHom.ker iT.ring = .span {u.val} ⊔ .span {s.val}) (htF : iF.comp tF = iT) (htS : iS.comp tS = iT) (hs : s.val ≠ 0)
    (prime : (Ideal.span {s.val}).IsPrime) (new : u.val ∉ Ideal.span {s.val}) : tF.IsDivisor (iF.form s) ∧
      ∀ w t : W.Form, u.val * w.val = t.val → (∀ x : W.Point, s.val ∈ x.ideal → w.val ∉ x.ideal) → tS.IsDivisor (iS.form t) := by
  have zF a : iF.ring a = 0 ↔ u.val ∣ a := by rw [← RingHom.mem_ker, kerF, Ideal.mem_span_singleton]
  have zS a : iS.ring a = 0 ↔ s.val ∣ a := by rw [← RingHom.mem_ker, kerS, Ideal.mem_span_singleton]
  have zT a : iT.ring a = 0 ↔ ∃ b c, b * u.val + c * s.val = a := by rw [← RingHom.mem_ker, kerT, ← Ideal.span_insert, Ideal.mem_span_pair]
  have cancel {a} (h : s.val ∣ u.val * a) : s.val ∣ a :=
    Ideal.mem_span_singleton.1 ((prime.mem_or_mem (Ideal.mem_span_singleton.2 h)).resolve_left new)
  have rF a : tF.ring (iF.ring a) = iT.ring a := by rw [← htF]; rfl
  have rS a : tS.ring (iS.ring a) = iT.ring a := by rw [← htS]; rfl
  refine ⟨?_, fun w t e unit => ?_⟩
  · refine .of_elements fun x _ => ⟨1, x.ideal.one_notMem, fun {a} h => ?_, by simpa [rF, zT] using ⟨0, 1, by simp⟩, fun {a} h => ?_⟩ <;>
      obtain ⟨a, rfl⟩ := oF.surjective a
    · obtain ⟨b, c, rfl⟩ := (zT a).1 (rF a ▸ h)
      simp [(zF u.val).2]
    · obtain ⟨b, e⟩ := (zF (s.val * a)).1 (by simpa using h)
      obtain ⟨c, rfl⟩ := cancel ⟨a, e.symm⟩
      exact (one_mul _).trans ((zF a).2 ⟨c, mul_left_cancel₀ hs (by rw [e]; ring)⟩)
  · refine .of_elements fun x _ => ⟨iS.ring w.val, mt (iS.mem_pt w.mem).2 (unit _ (by simp [iS.mem_pt s.mem, (zS s.val).2])), fun {a} h => ?_,
      by simp [← e, rS, (zT u.val).2 ⟨1, 0, by simp⟩], fun {a} h => ?_⟩ <;> obtain ⟨a, rfl⟩ := oS.surjective a
    · obtain ⟨b, c, rfl⟩ := (zT a).1 (rS a ▸ h)
      exact ⟨iS.ring b, by simp [(zS s.val).2, ← e]; ring⟩
    · simpa using (zS _).2 (cancel ((zS (u.val * (w.val * a))).1 (by simpa [← e, mul_assoc] using h)))

theorem isDivisor_of_ker [IsDomain W.A] {Y : Variety k} {D : Y.Covering Γ} {f : D.Hom C} [f.Onto] {s : W.Form}
    (ker : RingHom.ker f.ring = .span {s.val}) (ne : s.val ≠ 0) : f.IsDivisor s :=
  have z a : f.ring a = 0 ↔ s.val ∣ a := by rw [← RingHom.mem_ker, ker, Ideal.mem_span_singleton]
  .of_elements fun x _ => ⟨1, x.ideal.one_notMem, by simp [z], by simp [z], by simp [ne]⟩

namespace Conic

variable [hC : C.Smooth] {n : ℕ} {y : Fin n → W.Form} (Q : Conic y) {B : W.Params} {A : W.G} {ξ θ : C.Test ρ}

theorem smooth {θ : Fin n → C.Test ρ} (h : ∀ j, Carries B A ξ (y j) (θ j)) : (C.comap Q.π).Smooth := by
  refine ⟨fun x z => ?_⟩
  have z := (C.hom Q.π).mem_Z.1 z
  refine Q.isSmoothAt x (hC.out _ z) fun j m => ?_
  obtain ⟨Y, _, D, hD, f, -, div, ker, -⟩ := h j
  have := div.toOnto
  obtain ⟨w, e⟩ := Map.Onto.exists_pt f.toMap (x := Q.π.pt x) (by simpa [ker])
  exact moves_of_smooth f.alg div.surjective (e ▸ Map.Onto.ideal_pt f.toMap w) (hC.out _ z) (hD.out w (f.mem_Z.2 (e ▸ z))) (div.ker _ z)
    (div.regular _ z)

theorem exists_test [IsDomain W.A] (ne : ∀ j, (y j).val ≠ 0) {D : Q.V.Covering Γ} [D.Smooth] (π : D.Hom C) (e : π.toMap = Q.π) {j : Fin n}
    (h : Carries B A ξ (y j) θ) : ∃ b : D.Test ρ,
      (B.comap π.toMap).theta (chern (π.deg A) b) = (B.comap π.toMap).theta (chern (Q.u j.castSucc).deg (π.pull ξ)) ∧
      chern (Q.u (.last n)).deg b = chern (Q.u (.last n)).deg (π.pull θ) ∧ chern (Q.v 0).deg b = 0 ∧
      ∀ σ : C.Hom D, σ.ring (Q.v 0).val = 0 → σ.pull b = 0 := by
  have := Q.isDomain ne
  have : π.Linear := e ▸ Q.linear
  have rel := Q.val_rel j
  rw [← e] at rel
  obtain ⟨prime, new⟩ := Q.prime_last ne
  replace new := new j
  have hu := Q.u_ne ne j.castSucc
  have hs := Q.u_ne ne (.last n)
  have far x := Q.notMem x (Fin.zero_le j.castSucc)
  have near x := Q.notMem x (Fin.le_last j.succ)
  generalize Q.u j.castSucc = u at *
  generalize Q.u (.last n) = s at *
  obtain ⟨Y, _, DY, _, f, δ, div, kerY, rfl, eigen⟩ := h
  have := div.toOnto
  obtain ⟨F, _, DF, iF, _, kerF⟩ := exists_cut D (.span {u.val})
  obtain ⟨S, _, DS, iS, _, kerS⟩ := exists_cut D (.span {s.val})
  obtain ⟨T, _, DT, iT, oT, kerT⟩ := exists_cut D (.span {u.val} ⊔ .span {s.val})
  have zF : iF.ring u.val = 0 := kerF.ge (Ideal.mem_span_singleton_self _)
  have dF := isDivisor_of_ker kerF hu
  have dS := isDivisor_of_ker kerS hs
  obtain ⟨p, -, hp, -⟩ := exists_factor f (π.comp iF) (by simp [kerY, ← rel, zF])
  obtain ⟨tF, -, htF, oF⟩ := exists_factor iF iT (by rw [kerF, kerT]; exact le_sup_left)
  obtain ⟨tS, -, htS, oS⟩ := exists_factor iS iT (by rw [kerS, kerT]; exact le_sup_right)
  have := oF oT
  have := oS oT
  obtain ⟨dTF, dTS⟩ := isDivisor_meet iF iS iT tF tS kerF kerS kerT htF htS hs prime new
  have d1 := dTS 1 u (mul_one _) fun x _ => x.ideal.one_notMem
  have d2 : tS.IsDivisor ((π.comp iS).form (y j)) := dTS (Q.v j.succ) (π.form (y j)) rel near
  refine ⟨iF.gysin u.deg (p.pull δ), ?_, ?_, ?_, fun σ h => iF.pull_gysin_eq_zero σ (fun x _ w e => ?_) _ _⟩
  · have comm g (t : DY.Test ρ) : iF.gysin u.deg (p.pull (chern (f.deg g) t)) = chern (π.deg g) (iF.gysin u.deg (p.pull t)) := by
      rw [p.pull_chern, ← iF.gysin_chern, show p.deg (f.deg g) = iF.deg (π.deg g) from congr($(hp).deg g)]
    have theta (t : DY.Test ρ) : iF.gysin u.deg (p.pull ((B.comap f.toMap).theta t)) = (B.comap π.toMap).theta (iF.gysin u.deg (p.pull t)) := by
      simp only [Params.theta, Params.forms_comap]
      induction B.forms with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, Map.form_deg, comm, ih]
    rw [← comm, ← theta, eigen, theta, ← Hom.pull_comp, hp, Hom.pull_comp, dF.gysin_pull]
  · have e₁ := dTF.gysin_pull_comp p δ
    have e₂ := d2.gysin_congr (ρ := ρ) d1
    simp only [Map.form_deg] at e₁ e₂
    rw [← iF.gysin_chern, ← e₁, gysin_gysin, htF, ← dS.gysin_pull, ← Hom.pull_comp π, div.baseChange (g' := p.comp tF) d2 ?_, e₂, gysin_gysin, htS]
    · exact todd_swap ..
    · change ((f.comp p).comp tF).toMap = (π.comp (iS.comp tS)).toMap
      rw [hp, htS, ← htF]; rfl
  · rw [← iF.gysin_chern, ← iF.form_deg, chern_eq_zero _ fun x _ => mt (iF.mem_pt (Q.v 0).mem).2 (far _ (by simp [iF.mem_pt u.mem, zF]))]
    simp
  · exact far (iF.pt x) (by simp [iF.mem_pt u.mem, zF]) (by simp [e, σ.mem_pt (Q.v 0).mem, h])

end Conic

end RamanujanBound.Sign
