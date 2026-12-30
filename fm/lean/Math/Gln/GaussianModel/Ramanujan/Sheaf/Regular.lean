import Gln.GaussianModel.Ramanujan.Sheaf.Saturation
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Stalks
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

namespace RamanujanBound
open CategoryTheory Limits Function Variety Filter
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {g h : X.G}

namespace Variety

variable (X) in
def large : Filter X.G := ⨆ (h) (_ : X.Polarises h) (g), atTop.map fun n : ℕ => g + n • h

theorem eventually_large {P : X.G → Prop} : (∀ᶠ a in X.large, P a) ↔ ∀ h, X.Polarises h → ∀ g, ∀ᶠ n : ℕ in atTop, P (g + n • h) := by
  simp only [large, eventually_iSup, eventually_map]

theorem Polarises.tendsto_large (hh : X.Polarises h) (g : X.G) : Tendsto (fun n : ℕ => g + n • h) atTop X.large :=
  fun _ m => eventually_large.1 m h hh g

theorem tendsto_add_large (g : X.G) : Tendsto (· + g) X.large X.large := fun _ m =>
  eventually_large.2 fun h hh a => (eventually_large.1 m h hh (a + g)).mono fun n e => by rwa [add_right_comm] at e

instance [X.Projective] : X.large.NeBot := let ⟨_, hh⟩ := Projective.exists_polarises (X := X); (hh.tendsto_large 0).neBot

theorem Polarises.eventually_ray (hh : X.Polarises h) {P : X.G → Prop} (e : ∀ᶠ a in X.large, P a) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, P (g + n • h + m • h) :=
  (eventually_forall_ge_atTop.2 (eventually_large.1 e h hh g)).mono fun n e m => by simpa [add_smul, add_assoc] using e (n + m)

theorem Generated.system (hg : X.Generated g) : ∃ (n : ℕ) (S : X.System (Fin n)), S.deg = g :=
  let ⟨n, s, a, b⟩ := hg.exists_forms; ⟨n, ⟨g, s, a, b⟩, rfl⟩

theorem System.avoids {σ : Type} (S : X.System σ) (Z : Set X.Point) : X.Avoids Z S.form := 
  fun x _ => (avoids_univ (s := S.form)).2 S.irr_le x trivial

def Mod.IsRegular (M : X.Mod) : Prop := ∀ᶠ a in X.large, M.Good a

theorem Mod.IsRegular.regular {M : X.Mod} (r : M.IsRegular) (hh : X.Polarises h) (g : X.G) : ∀ᶠ n : ℕ in atTop, M.Regular h (g + n • h) :=
  hh.eventually_ray r g

theorem exists_system_large [X.Projective] {P : X.G → Prop} (e : ∀ᶠ a in X.large, P a) (g : X.G) :
    ∃ (n : ℕ) (S : X.System (Fin n)), X.Polarises S.deg ∧ ∀ m : ℕ, m ≠ 0 → P (g + m • S.deg) := by
  obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
  obtain ⟨N, e⟩ := eventually_atTop.1 (eventually_large.1 e h hh g)
  obtain ⟨n, S, d⟩ := (gen.nsmul (N + 1)).system
  refine ⟨n, S, d ▸ hh.nsmul N.succ_ne_zero, fun m z => ?_⟩
  rw [d, smul_smul]; exact e _ (by nlinarith [Nat.pos_of_ne_zero z])

end Variety

variable {C : Type} [SmallCategory C] [Abelian C] {E F : X.Sheaf C}

theorem definable_of_forms {Z : Set X.Point} {M : X.Mod} (sat : X.SaturatedOn Z M) (ρ : FreydMitchellRing C → (M ⟶ M)) {ι κ : Type} [Finite ι] [Finite κ]
    {s : ι → X.Form} {t : κ → X.Form} (as : X.Avoids Z s) (av : X.Avoids Z t) (a : X.G) {P : ι → Set M} {Q : ι × ι × κ → Set M}
    (hP : ∀ i, Definable (fun r => ρ r) (P i)) (hQ : ∀ l, Definable (fun r => ρ r) (Q l)) (deg : ∀ i, P i ⊆ M.deg ((s i).deg + a))
    (mem : ∀ i, ∀ m ∈ M.deg a, (s i).val • m ∈ P i)
    (mem' : ∀ i j l, ∀ m ∈ P i, ((t l).val * (s j).val) • m ∈ Q (i, j, l) ∩ Q (j, i, l)) : Definable (fun r => ρ r) (M.deg a : Set M) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine .of_kernel (M.deg a).toAddSubgroup hP hQ (fun i => DistribSMul.toAddMonoidHom M (s i).val)
    (fun i l => DistribSMul.toAddMonoidHom M
      ((if i = l.2.1 then (t l.2.2).val * (s l.1).val else 0) - if i = l.1 then (t l.2.2).val * (s l.2.1).val else 0))
    (fun r _ => (ρ r).map_mem) (by simp) (fun _ _ r _ => ((ρ r).hom.map_smul ..).symm) ?_ (fun m _ e => sat.cancel as (by simpa using e)) fun n => ?_
  · rintro i ⟨j, j', l⟩ n hn
    obtain ⟨W, φ, _, e, _⟩ := hQ (j, j', l)
    rw [DistribSMul.toAddMonoidHom_apply, sub_smul, ← e]
    apply φ.range.sub_mem <;> split_ifs with c
    exacts [e.ge (c ▸ mem' i j l n hn).2, by simp, e.ge (c ▸ mem' i j' l n hn).1, by simp]
  simp only [DistribSMul.toAddMonoidHom_apply, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Fintype.sum_ite_eq', sub_eq_zero, mul_smul]
  refine ⟨fun ⟨m, hm, e⟩ => ⟨fun i => e i ▸ mem i m hm, fun l => by simp only [← e]; module⟩, fun ⟨p, e⟩ => ?_⟩
  obtain ⟨m, c⟩ := sat.glue s n as fun i j => sat.cancel av fun l => e (i, j, l)
  exact ⟨m, sat.mem_deg fun x hx => let ⟨i, z⟩ := as x hx; ⟨_, z, c i ▸ deg i (p i)⟩, c⟩

theorem definable_of_ray {M : X.Mod} (sat : X.SaturatedOn .univ M) (ρ : FreydMitchellRing C → (M ⟶ M)) (hh : X.Ample h)
    (e : ∀ᶠ n : ℕ in atTop, Definable (fun r => ρ r) (M.deg (g + n • h) : Set M)) (a : X.G) : Definable (fun r => ρ r) (M.deg a : Set M) := by
  obtain ⟨N, e, p, q⟩ := ((eventually_forall_ge_atTop.2 e).and ((hh.eventually_generated (g - a)).and (hh.eventually_generated (a - g)))).exists
  obtain ⟨_, S, p⟩ := p.system
  obtain ⟨_, S', q⟩ := q.system
  have d i : (S.form i).deg + a = g + N • h := by simp only [System.form_deg, p]; abel
  exact definable_of_forms sat ρ (S.avoids _) (S'.avoids _) a (fun _ => e N le_rfl) (fun _ => e (3 * N) (by omega)) (fun i => by rw [d])
    (fun i m hm => M.smul_mem' (S.mem i) hm (d i)) fun i j l m hm =>
      and_self_iff.2 (M.smul_mem' (X.mul_mem (S'.mem l) (S.mem j) rfl) hm (by rw [p, q]; module))

namespace GrMod

class IsRegular (E : X.Sheaf C) : Prop where
  out : E.el.IsRegular

theorem isRegular (E : X.Sheaf C) [r : E.IsRegular] : ∀ᶠ a in X.large, E.el.Good a := r.out

section Functors
variable {D : Type*} [Category D] [Abelian D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {R : Type*} [Ring R]
  (U : D ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

omit T in
theorem _root_.RamanujanBound.Variety.Mod.koszulExact_iff_solves (M : X.Mod) {σ : Type} [Fintype σ] [LinearOrder σ] (s : σ → X.Form) (p : ℕ) (g : X.G) :
    M.KoszulExact s p g ↔ M.Solves (fun A => g + ∑ i ∈ A, (s i).deg) (fun A B => Koszul.coef (fun i => (s i).val) B A)
      fun A => Sum.elim (fun B => Koszul.coef (fun i => (s i).val) B A) fun B : {B : Finset σ // B.card ≠ p} => if A = B then 1 else 0 := by
  refine forall_congr' fun c => ?_
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← Koszul.d_eq_sum, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq', Subtype.forall, funext_iff]
  exact ⟨fun h a b => h ⟨a, b.2⟩ b.1, fun h a b => h a.1 ⟨b, a.2⟩⟩

theorem koszulExact_mod {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → X.Form} {p : ℕ} (e : E.el.KoszulExact s p g) :
    ((E.map T).mod U).KoszulExact s p g := by
  rw [Mod.koszulExact_iff_solves] at e ⊢
  have d A B : Koszul.coef (fun i => (s i).val) B A ∈ X.deg (g + ∑ i ∈ B, (s i).deg - (g + ∑ i ∈ A, (s i).deg)) := sum_mem fun i m => by
    split_ifs with c
    exacts [zsmul_mem (by simpa [← c, Finset.sum_erase_eq_sub m] using (s i).mem) _, zero_mem _]
  refine e.map (r := Sum.elim (fun A => g + ∑ i ∈ A, (s i).deg) fun A => g + ∑ i ∈ A.1, (s i).deg) d ?_ T U
  rintro A (B | B)
  · exact d A B
  · dsimp; split_ifs with c <;> simp [c, X.one_mem]

theorem regular_mod (hh : X.Polarises h) (r : E.el.Regular h g) : ((E.map T).mod U).Regular h g := fun n => by
  obtain ⟨N, z, p⟩ := ((eventually_ne_atTop 0).and hh.ample.generated).exists
  obtain ⟨_, S, p⟩ := p.system
  have hS := p ▸ hh.nsmul z
  exact ((Mod.regular_iff S hS).2 fun m i => koszulExact_mod T U ((Mod.regular_iff S hS).1 (p ▸ (r.add n).nsmul N) m i)).good

theorem isRegular_mod [r : E.IsRegular] : ((E.map T).mod U).IsRegular :=
  eventually_large.2 fun _ hh g => (r.out.regular hh g).mono fun _ r => (regular_mod T U hh r).good

variable [X.Projective]

omit T in
theorem _root_.RamanujanBound.Variety.Mod.Regular.good_sum {M : X.Mod} {σ : Type} {S : X.System σ} (r : M.Regular S.deg (g + S.deg)) (A : Finset σ) (n : A.Nonempty) :
    M.Good (g + ∑ j ∈ A, (S.form j).deg) := by
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero n.card_ne_zero
  simpa [e, succ_nsmul', add_assoc] using r m

omit T in
theorem _root_.RamanujanBound.Variety.Mod.IsRegular.exists_system {M : X.Mod} (r : M.IsRegular) (g : X.G) :
    ∃ (n : ℕ) (S : X.System (Fin n)), X.Polarises S.deg ∧ M.Regular S.deg (g + S.deg) :=
  let ⟨n, S, hS, e⟩ := exists_system_large r g; ⟨n, S, hS, fun m => by simpa [succ_nsmul', add_assoc] using e (m + 1)⟩

theorem H_eq_bot_mod [r : E.IsRegular] {i : ℕ} (e : (E.el.H i).deg g = ⊥) : (((E.map T).mod U).H i).deg g = ⊥ := by
  obtain ⟨n, S, hS, r⟩ := r.out.exists_system g
  have r' := regular_mod T U hS r
  obtain _ | i := i
  swap
  · exact (Mod.H_succ_eq_bot_iff (s := S.form) S.irr_le r'.good_sum).2 (koszulExact_mod T U ((Mod.H_succ_eq_bot_iff (s := S.form) S.irr_le r.good_sum).1 e))
  have k (M : X.Mod) (r : M.Regular S.deg (g + S.deg)) : (M.H 0).deg g = ⊥ ↔ M.Solves (ι := Empty) (fun A => g + ∑ i ∈ A, (S.form i).deg) 0
      fun A => Sum.elim (fun B => Koszul.coef (fun i => (S.form i).val) B A) fun B : {B : Finset (Fin n) // B.card ≠ 1} => if A = B then 1 else 0 := by
    refine (Mod.H_zero_eq_bot_iff (s := S.form) S.irr_le r.good_sum).trans (forall_congr' fun c => ?_)
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← Koszul.d_eq_sum, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq', Subtype.forall, funext_iff,
      Fintype.sum_empty, exists_const, Pi.zero_apply, eq_comm (a := (0 : M))]
    exact ⟨fun h a b => h ⟨a, b.2⟩ b.1, fun h a b => h a.1 ⟨b, a.2⟩⟩
  refine (k _ r').2 (((k _ r).1 e).map (p := Empty.elim)
    (r := Sum.elim (fun A => g + ∑ i ∈ A, (S.form i).deg) fun A => g + ∑ i ∈ A.1, (S.form i).deg) (by simp) ?_ T U)
  rintro A (B | B)
  · refine sum_mem fun i m => ?_
    split_ifs with c
    exacts [zsmul_mem (by simpa [← c, Finset.sum_erase_eq_sub m, -Finset.sum_const] using S.mem i) _, zero_mem _]
  · dsimp; split_ifs with c <;> simp [c, X.one_mem]

theorem deep_mod [E.IsRegular] {d : ℕ} (e : E.el.Deep d h g) : ((E.map T).mod U).Deep d h g := fun i l n => H_eq_bot_mod T U (e i l n)
end Functors

section
variable {D : Type} [SmallCategory D] [Abelian D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

instance [E.IsRegular] : IsRegular (E.map T) := ⟨isRegular_mod T _⟩
theorem regular_map (hh : X.Polarises h) (r : E.el.Regular h g) : (E.map T).el.Regular h g := regular_mod T _ hh r
theorem deep_map [X.Projective] [E.IsRegular] {d : ℕ} (e : E.el.Deep d h g) : (E.map T).el.Deep d h g := deep_mod T _ e
end

theorem good_iff_of_iso (e : E ≅ F) : E.el.Good g ↔ F.el.Good g := Mod.good_congr e.hom.el ((isIso_iff_mod (FreydMitchellEmbedding C) _).1 inferInstance)
theorem IsRegular.of_iso [E.IsRegular] (e : E ≅ F) : F.IsRegular := ⟨E.isRegular.mono fun _ => (good_iff_of_iso e).1⟩

variable [X.Projective]

theorem _root_.RamanujanBound.Variety.Mod.Good.bijOn_hom {M N : X.Mod} {f : M ⟶ N} (a : M.Good g) (b : N.Good g) (i : X.IsoOn .univ f.hom) :
    (∀ m ∈ M.deg g, f m = 0 → m = 0) ∧ ∀ n ∈ N.deg g, ∃ m ∈ M.deg g, f m = n := by
  have j := Mod.mapH_bijective i 0
  refine ⟨fun m hm z => a.bijOn.injOn hm (zero_mem _) (j.1 (by simp [z])), fun n hn => ?_⟩
  obtain ⟨c, hc, e⟩ := Mod.exists_preimage (Mod.mapH f 0) (N.toH.map_mem hn) (j.2 _)
  obtain ⟨m, hm, rfl⟩ := a.exists hc
  exact ⟨m, hm, b.bijOn.injOn (f.map_mem hm) hn ((mapH_toH ..).symm.trans e)⟩

theorem isIso_app_of_good {f : E ⟶ F} (i : X.IsoOn .univ f.el.hom) (a : E.el.Good g) (b : F.el.Good g) : IsIso (f.app g) := by
  obtain ⟨p, q⟩ := a.bijOn_hom b i
  refine (isIso_iff_elements (FreydMitchellEmbedding C) _).2 ⟨(injective_iff_map_eq_zero _).2 fun m => by simpa using p (E.of _ g m), fun n => ?_⟩
  simpa [mem_deg] using q (F.of _ g n)

instance (priority := 90) hasSat [r : E.IsRegular] : HasSat .univ E := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  have sat : X.SaturatedOn .univ (E.el.H 0) := saturated_H _
  let ρ r := Mod.mapH (E.op (FreydMitchellEmbedding C) r) 0
  have c r m : E.el.toH (E.op _ r m) = ρ r (E.el.toH m) := (mapH_toH ..).symm
  obtain ⟨F, e, b, eq⟩ := exists_sheaf (E.el.H 0) (fun r => (ρ r).hom) <| definable_of_ray sat ρ hh.ample <|
    (eventually_large.1 r.out h hh 0).mono fun n good => good.bijOn.image_eq ▸ (E.definable _).image E.el.toH.hom.toAddMonoidHom good.bijOn.injOn c
  obtain ⟨u, hu⟩ := Mod.exists_lift E.el.toH b.1 fun _ => b.2 _
  replace hu m : e (u m) = E.el.toH m := congr($hu m)
  refine ⟨F, ofElementMap u fun r m => b.1 (by rw [hu, eq, hu, c]), sat.of_equiv (.ofBijective e.hom b), fun a x _ => ?_⟩
  obtain ⟨n, S, _, r⟩ := r.out.exists_system a
  obtain ⟨i, z⟩ := S.avoids .univ x trivial
  simp only [Hom.el, modMap_ofEl]
  refine ⟨_, z, fun m hm z => r.good.eq_zero (E.el.smul_mem' (S.mem i) hm) (Submodule.smul_mem _ _ (toH_eq_zero.1 ?_)), fun n hn => ?_⟩
  · exact (hu m).symm.trans (by simp [z])
  · exact (r.good.exists (e.map_mem (F.el.smul_mem' (S.mem i) hn))).imp fun m p => b.1 ((hu m).trans p.2)

theorem good_sat [HasSat .univ E] : E.sat.el.Good g ↔ ∀ i, (E.el.H (i + 1)).deg g = ⊥ := by
  have e i : (E.el.H i).deg g = ⊥ ↔ (E.sat.el.H i).deg g = ⊥ := by
    simp only [← Submodule.subsingleton_iff_eq_bot]
    exact (Mod.partEquiv (Mod.isoOfBijective (Mod.mapH E.toSat.el i) (Mod.mapH_bijective (E.isoNear_toSatOn _).isoOn i)) g).subsingleton_congr
  have b := Mod.saturated_iff.1 (E.saturated .univ)
  simp only [e]
  exact ⟨fun h => h.higher, .of (fun m _ t => (map_eq_zero_iff _ b.1).1 (toH_eq_zero.2 t)) fun c _ => b.2 c⟩

instance [E.IsRegular] : E.sat.IsRegular := ⟨E.isRegular.mono fun _ h => good_sat.2 h.higher⟩

theorem isIso_toSat_app [HasSat .univ E] (h : E.el.Good g) : IsIso (E.toSat.app g) :=
  isIso_app_of_good (E.isoNear_toSatOn _).isoOn h (good_sat.2 h.higher)

end GrMod
end
end RamanujanBound
