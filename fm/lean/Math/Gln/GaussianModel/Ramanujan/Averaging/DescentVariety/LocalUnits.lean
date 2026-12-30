import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

namespace RamanujanBound.Average.Stage

open Variety Function

variable {k : Type} [CommRing k] {X : Variety k} {S : Set X.Point} {ι M : Type} [AddCommGroup M] [Module X.A M]

theorem saturated_pi {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] (h : ∀ i, X.SaturatedOn S (M i)) :
    X.SaturatedOn S (∀ i, M i) where
  eq_zero e := funext fun i => (h i).eq_zero fun x hx => (e x hx).imp fun _ e => ⟨e.1, congrFun e.2 i⟩
  glue s m a e := by
    choose n hn using fun i => (h i).glue s (m · i) a fun j l => congrFun (e j l) i
    exact ⟨n, fun j => funext fun i => hn i j⟩

variable [IsNoetherianRing X.A] (h : X.SaturatedOn S M)
include h

theorem exists_frac {s : ι → X.Form} (a : X.Avoids S s) (t : ι → X.A) (e : ∀ i j (m : M), ((s i).val * t j - (s j).val * t i) • m = 0) :
    ∃ u : M →ₗ[X.A] M, ∀ i m, (s i).val • u m = t i • m := by
  choose u hu using fun m : M => h.glue' s (t · • m) a fun i j => by simpa [sub_smul, mul_smul, sub_eq_zero] using e i j m
  refine ⟨⟨⟨u, fun m n => h.cancel a (by simp [hu])⟩, fun c m => h.cancel a fun i => ?_⟩, fun i m => hu m i⟩
  simp [hu, smul_comm _ c]

theorem exists_unit {s t : ι → X.Form} (a : X.Avoids S s) (b : X.Avoids S t)
    (e : ∀ i j (m : M), ((s i).val * (t j).val - (s j).val * (t i).val) • m = 0) : ∃ u : M ≃ₗ[X.A] M, ∀ i m, (s i).val • u m = (t i).val • m := by
  obtain ⟨u, hu⟩ := exists_frac h a _ e
  obtain ⟨v, hv⟩ := exists_frac h b (s · |>.val) fun i j m => by simpa only [mul_comm] using e j i m
  exact ⟨⟨u, v, fun m => h.cancel b fun i => by simp [hu, hv], fun m => h.cancel a fun i => by simp [hu, hv]⟩, hu⟩

theorem bijective_smul (s : X.Form) (e : ∀ x ∈ S, s.val ∈ x.ideal → ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ m : M, t.val • m = 0) :
    Bijective fun m : M => s.val • m := by
  have a : X.Avoids S fun i : Option {t : X.Form // ∀ m : M, t.val • m = 0} => i.elim s (·.1) := fun x hx => by
    by_cases m : s.val ∈ x.ideal
    · obtain ⟨t, n, z⟩ := e x hx m
      exact ⟨some ⟨t, z⟩, n⟩
    · exact ⟨none, m⟩
  obtain ⟨u, hu⟩ := exists_frac h a (·.elim 1 0) (by rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) <;> simp [*])
  exact bijective_iff_has_inverse.2 ⟨u, fun m => by simpa using hu none m, fun m => by simpa using hu none m⟩

end RamanujanBound.Average.Stage
