import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

namespace RamanujanBound.Variety
open CategoryTheory Function

variable {k : Type} [CommRing k] {X : Variety k} {T T' : Set X.Point} {ι κ : Type} {s : ι → X.Form}

variable (X) in
def Avoids (T : Set X.Point) (s : ι → X.Form) : Prop := ∀ x ∈ T, ∃ i, (s i).val ∉ x.ideal

theorem Avoids.exists_finset [IsNoetherianRing X.A] (h : X.Avoids T s) : ∃ t : Finset ι, X.Avoids T fun i : t => s i := by
  classical
  obtain ⟨_, ⟨t, rfl⟩, max⟩ := wellFounded_gt.has_min _ (Set.range_nonempty fun t : Finset ι => ⨆ i ∈ t, Ideal.span {(s i).val})
  have ht : ⨆ i, Ideal.span {(s i).val} ≤ ⨆ i ∈ t, Ideal.span {(s i).val} := iSup_le fun i => by
    simpa only [Finset.iSup_insert, gt_iff_lt, right_lt_sup, not_not] using max _ ⟨insert i t, rfl⟩
  refine ⟨t, fun x hx => by_contra fun n => ?_⟩
  obtain ⟨i, hi⟩ := h x hx
  exact hi ((ht.trans (by simpa using n)) (Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)))

theorem avoids_univ : X.Avoids .univ s ↔ X.irr ≤ (Ideal.span (.range fun i => (s i).val)).radical := by
  refine ⟨fun h => ?_, fun h x _ => by_contra fun n => x.relevant (h.trans (x.isPrime.radical_le_iff.2 ?_))⟩
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, _⟩ => by_contra fun n => ?_
    obtain ⟨i, hi⟩ := h (.of P n) trivial
    exact hi ((mem_core (s i).mem).2 (l (Ideal.subset_span ⟨i, rfl⟩)))
  · simpa [Ideal.span_le, Set.range_subset_iff] using n

theorem Avoids.pow (h : X.Avoids T s) (n : ι → ℕ) : X.Avoids T fun i => s i ^ n i :=
  fun x hx => (h x hx).imp fun _ => mt (x.isPrime.mem_of_pow_mem _)

theorem Avoids.mul {t : κ → X.Form} (h : X.Avoids T s) (h' : X.Avoids T t) : X.Avoids T fun p : ι × κ => s p.1 * t p.2 :=
  fun x hx => let ⟨i, a⟩ := h x hx; let ⟨j, b⟩ := h' x hx; ⟨(i, j), x.isPrime.mul_notMem a b⟩

variable (X) in
structure SaturatedOn (T : Set X.Point) (M : Type) [AddCommGroup M] [Module X.A M] : Prop where
  eq_zero {m : M} : (∀ x ∈ T, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0) → m = 0
  glue {ι : Type} [Finite ι] (s : ι → X.Form) (m : ι → M) : X.Avoids T s → (∀ i j, (s i).val • m j = (s j).val • m i) → ∃ n, ∀ i, (s i).val • n = m i

namespace SaturatedOn
section
variable {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] (h : X.SaturatedOn T M)
include h

theorem eq {m n : M} (e : ∀ x ∈ T, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = s.val • n) : m = n :=
  sub_eq_zero.1 (h.eq_zero (by simpa [smul_sub, sub_eq_zero]))

theorem cancel (a : X.Avoids T s) {m n : M} (e : ∀ i, (s i).val • m = (s i).val • n) : m = n :=
  h.eq fun x hx => let ⟨i, n⟩ := a x hx; ⟨_, n, e i⟩

theorem mono (l : T ⊆ T') : X.SaturatedOn T' M := ⟨fun e => h.eq_zero fun x m => e x (l m), fun s m a => h.glue s m fun x m => a x (l m)⟩

theorem glue' [IsNoetherianRing X.A] (s : ι → X.Form) (m : ι → M) (a : X.Avoids T s) (e : ∀ i j, (s i).val • m j = (s j).val • m i) :
    ∃ n, ∀ i, (s i).val • n = m i := by
  obtain ⟨t, a⟩ := a.exists_finset
  obtain ⟨n, hn⟩ := h.glue _ (fun i => m i.1) a fun _ _ => e ..
  exact ⟨n, fun i => h.cancel a fun j => by rw [smul_comm, hn, e]⟩

theorem of_exact (h' : X.SaturatedOn T P) {f : N →ₗ[X.A] M} {g : M →ₗ[X.A] P} (i : Injective f) (e : Exact f g) : X.SaturatedOn T N where
  eq_zero z := i (h.eq fun x hx => (z x hx).imp fun s c => ⟨c.1, by simp [← map_smul, c.2]⟩)
  glue s m a c := by
    obtain ⟨n, hn⟩ := h.glue s (f ∘ m) a fun i j => by simpa using congr(f $(c i j))
    obtain ⟨n, rfl⟩ := (e n).1 (h'.cancel a fun i => by rw [← map_smul, hn]; simp [e.apply_apply_eq_zero])
    exact ⟨n, fun j => i (by simpa using hn j)⟩

theorem of_equiv (e : N ≃ₗ[X.A] M) : X.SaturatedOn T N := h.of_exact h (f := e) (g := 0) e.injective fun m => by simp
end

section
variable {M N : X.Mod} {P : Type} [AddCommGroup P] [Module X.A P] (h : X.SaturatedOn T P) {f : M ⟶ N}
include h

theorem hom_ext (hf : X.SurjOn T f.hom) {u v : N →ₗ[X.A] P} (e : ∀ m, u (f m) = v (f m)) : u = v := LinearMap.ext fun n =>
  h.eq fun x hx => ((Mod.surjOn_iff f).1 hf x hx n).imp fun s ⟨a, m, b⟩ => ⟨a, by simpa [b] using e m⟩

theorem exists_extend [IsNoetherianRing X.A] (hf : X.IsoOn T f.hom) (u : M →ₗ[X.A] P) : ∃ v : N →ₗ[X.A] P, ∀ m, v (f m) = u m := by
  have onto := (Mod.surjOn_iff f).1 hf.surj
  have k {m m'} (e : f m = f m') : u m = u m' := h.eq fun x hx =>
    ((Mod.injOn_iff f).1 hf.inj x hx (m - m') (by simp [e])).imp fun s c => ⟨c.1, by simpa [smul_sub, sub_eq_zero] using congrArg u c.2⟩
  have e n : ∃ p : P, ∀ (s : X.Form) m, f m = s.val • n → s.val • p = u m :=
    (h.glue' (ι := {p : X.Form × M // f p.2 = p.1.val • n}) (·.1.1) (u ·.1.2) (fun x hx => let ⟨s, a, m, b⟩ := onto x hx n; ⟨⟨(s, m), b⟩, a⟩)
      fun i j => by simpa using k (m := i.1.1.val • j.1.2) (m' := j.1.1.val • i.1.2) (by simpa [i.2, j.2] using smul_comm ..)).imp
        fun p e s m c => e ⟨(s, m), c⟩
  choose v hv using e
  refine ⟨⟨⟨v, fun n n' => h.eq fun x hx => ?_⟩, fun c n => h.eq fun x hx => ?_⟩, fun m => by simpa using hv (f m) 1 m⟩
  · obtain ⟨s, a, m, b⟩ := onto x hx n
    obtain ⟨t, a', m', b'⟩ := onto x hx n'
    refine ⟨s * t, x.isPrime.mul_notMem a a', ?_⟩
    rw [hv _ _ (t.val • m + s.val • m') (by simp [b, b']; module)]; simp [← hv _ _ _ b, ← hv _ _ _ b']; module
  · obtain ⟨s, a, m, b⟩ := onto x hx n
    refine ⟨s, a, (hv _ _ (c • m) (by simp [b]; module)).trans ?_⟩
    simp [← hv _ _ _ b]; module
end

variable {M N P : X.Mod} (h : X.SaturatedOn T P) {f : M ⟶ N} {g : X.G}
include h

theorem mem_deg {p : P} (e : ∀ x ∈ T, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • p ∈ P.deg (s.deg + g)) : p ∈ P.deg g :=
  P.mem_iff_proj.2 (h.eq fun x hx => (e x hx).imp fun s c => ⟨c.1, by rw [← P.proj_add_smul s.mem, P.proj_of_mem c.2]⟩)

theorem mem_homDeg (hf : X.SurjOn T f.hom) {v : N →ₗ[X.A] P} (e : ∀ d, ∀ m ∈ M.deg d, v (f m) ∈ P.deg (d + g)) : v ∈ N.homDeg P g :=
  fun d n hn => h.mem_deg fun x hx => ((Mod.surjOn_iff f).1 hf x hx n).imp fun s c => ⟨c.1, by
    obtain ⟨m, hm, b⟩ := Mod.exists_preimage f (N.smul_mem s.mem hn) c.2
    simpa [b, add_assoc] using e _ m hm⟩

theorem exists_hom [IsNoetherianRing X.A] (hf : X.IsoOn T f.hom) (u : M ⟶ P) : ∃ v : N ⟶ P, ∀ m, v (f m) = u m := by
  obtain ⟨v, e⟩ := h.exists_extend hf u.hom
  exact ⟨⟨v, fun hn => by simpa using h.mem_homDeg (g := 0) hf.surj (v := v) (fun d m hm => by simpa [e] using u.map_mem hm) _ _ hn⟩, e⟩

theorem injective {f : P ⟶ N} (hf : X.InjOn T f.hom) : Injective f.hom :=
  (injective_iff_map_eq_zero _).2 fun m e => h.eq_zero fun x hx => (Mod.injOn_iff f).1 hf x hx m e

theorem exists_eq [IsNoetherianRing X.A] (h' : X.SaturatedOn T N) {f : P ⟶ N} (hf : X.InjOn T f.hom) {n : N}
    (e : ∀ x ∈ T, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, f m = s.val • n) : ∃ m, f m = n := by
  have a : X.Avoids T fun p : {p : X.Form × P // f p.2 = p.1.val • n} => p.1.1 := fun x hx => let ⟨s, a, m, b⟩ := e x hx; ⟨⟨(s, m), b⟩, a⟩
  obtain ⟨m, hm⟩ := h.glue' _ (·.1.2) a fun i j => h.injective hf (by simpa [i.2, j.2] using smul_comm ..)
  exact ⟨m, h'.cancel a fun i => by rw [← map_smul, hm, i.2]⟩

theorem bijective [IsNoetherianRing X.A] (h' : X.SaturatedOn T N) {f : P ⟶ N} (hf : X.IsoOn T f.hom) : Bijective f.hom :=
  ⟨h.injective hf.inj, fun n => h.exists_eq h' hf.inj fun x hx => (Mod.surjOn_iff f).1 hf.surj x hx n⟩

end SaturatedOn

theorem saturated_H (M : Type) [AddCommGroup M] [Module X.A M] : X.SaturatedOn .univ (X.H 0 M) where
  eq_zero {m} e := (X.torsion_H M).le fun a ha => by
    obtain ⟨n, h⟩ := (avoids_univ (s := fun s : {s : X.Form // s.val • m = 0} => s.1)).1 (fun x hx => let ⟨s, a, b⟩ := e x hx; ⟨⟨s, b⟩, a⟩) ha
    exact ⟨n, (Ideal.span_le (I := (LinearMap.toSpanSingleton X.A _ m).ker)).2 (by rintro _ ⟨s, rfl⟩; exact s.2) h⟩
  glue s m a := exists_glue _ (avoids_univ.1 a) m

theorem Mod.isoOn_univ_toH_hom (M : X.Mod) : X.IsoOn .univ M.toH.hom := (Mod.isoOn_univ _).2 ⟨X.null_ker_toH M, X.null_coker_toH M⟩

theorem Mod.saturated_iff [IsNoetherianRing X.A] {M : X.Mod} : X.SaturatedOn .univ M ↔ Bijective (X.toH M) :=
  ⟨fun h => h.bijective (N := M.H 0) (saturated_H M) M.isoOn_univ_toH_hom, fun h => (saturated_H M).of_equiv (.ofBijective _ h)⟩

end RamanujanBound.Variety
