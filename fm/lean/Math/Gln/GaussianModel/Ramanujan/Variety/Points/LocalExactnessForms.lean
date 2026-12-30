import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety.Mod
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {S Z : Set X.Point} (f : M ⟶ N) (g : N ⟶ P)

theorem injOn_iff : X.InjOn S f.hom ↔ ∀ x ∈ S, ∀ m, f m = 0 → ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0 :=
  Variety.injOn_iff.trans <| forall₂_congr fun _ _ =>
    ⟨fun h _ e => M.exists_form_of_deg (S := ⊥) (T := f.hom.ker) (fun _ m _ => h m) e, fun h m e => (h m e).elim fun _ e => ⟨_, e⟩⟩

theorem surjOn_iff : X.SurjOn S f.hom ↔ ∀ x ∈ S, ∀ n, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, f m = s.val • n :=
  Variety.surjOn_iff.trans <| forall₂_congr fun _ _ =>
    ⟨fun h _ => N.exists_form_of_deg (S := f.hom.range) (T := ⊤) (fun _ m _ _ => h m) trivial, fun h m => (h m).elim fun _ e => ⟨_, e⟩⟩

theorem exactOn_iff (h : ∀ m, g (f m) = 0) :
    X.ExactOn S f.hom g.hom ↔ ∀ x ∈ S, ∀ n, g n = 0 → ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m, f m = s.val • n :=
  (Variety.exactOn_iff h).trans <| forall₂_congr fun _ _ =>
    ⟨fun h _ e => N.exists_form_of_deg (S := f.hom.range) (T := g.hom.ker) (fun _ m _ => h m) e, fun h m e => (h m e).elim fun _ e => ⟨_, e⟩⟩

theorem injOn_of_deg (h : ∀ x ∈ S, ∀ d, ∀ m ∈ M.deg d, f m = 0 → ∃ a ∉ x.ideal, a • m = 0) : X.InjOn S f.hom :=
  (injOn_iff f).2 fun x hx _ e => M.exists_form_of_deg (S := ⊥) (T := f.hom.ker) (h x hx) e

theorem surjOn_of_deg (h : ∀ x ∈ S, ∀ d, ∀ n ∈ N.deg d, ∃ a ∉ x.ideal, ∃ m, f m = a • n) : X.SurjOn S f.hom :=
  (surjOn_iff f).2 fun x hx _ => N.exists_form_of_deg (S := f.hom.range) (T := ⊤) (fun d n m _ => h x hx d n m) trivial

theorem exactOn_of_deg (z : ∀ m, g (f m) = 0) (h : ∀ x ∈ S, ∀ d, ∀ n ∈ N.deg d, g n = 0 → ∃ a ∉ x.ideal, ∃ m, f m = a • n) :
    X.ExactOn S f.hom g.hom :=
  (exactOn_iff f g z).2 fun x hx _ e => N.exists_form_of_deg (S := f.hom.range) (T := g.hom.ker) (h x hx) e

theorem injOn_univ : X.InjOn .univ f.hom ↔ X.Null f.hom.ker := by rw [injOn_iff_disjoint, Set.univ_disjoint, (ker f).null_iff]
theorem surjOn_univ : X.SurjOn .univ f.hom ↔ X.Null (N ⧸ f.hom.range) := by rw [surjOn_iff_disjoint, Set.univ_disjoint, (coker f).null_iff]
theorem isoOn_univ : X.IsoOn .univ f.hom ↔ X.Null f.hom.ker ∧ X.Null (N ⧸ f.hom.range) := by rw [isoOn_iff, injOn_univ, surjOn_univ]

private def toKer (h : ∀ m, g (f m) = 0) : M ⟶ ker g := ⟨f.hom.codRestrict g.hom.ker h, f.map_mem⟩

theorem exactOn_univ (h : ∀ m, g (f m) = 0) :
    X.ExactOn .univ f.hom g.hom ↔ ∀ n, g n = 0 → ∀ a ∈ X.irr, ∃ (i : ℕ) (m : M), f m = a ^ i • n :=
  (exactOn_iff_surjOn h).trans <| (surjOn_univ (toKer f g h)).trans <| null_quotient.trans <| by simp [toKer, Subtype.ext_iff, LinearMap.codRestrict]

variable {s : X.Form} (hs : s.val ∈ X.irr.radical)

include hs in
theorem injOn_chart : X.InjOn s.chart f.hom ↔ ∀ m, f m = 0 → ∃ i : ℕ, s.val ^ i • m = 0 :=
  injOn_iff_disjoint.trans (((ker f).disjoint_chart_supp hs).trans (by simp))

include hs in
theorem surjOn_chart : X.SurjOn s.chart f.hom ↔ ∀ n, ∃ (i : ℕ) (m : M), f m = s.val ^ i • n :=
  surjOn_iff_disjoint.trans <| ((coker f).disjoint_chart_supp hs).trans <| (Submodule.Quotient.mk_surjective _).forall.trans <|
    forall_congr' fun _ => exists_congr fun _ => Submodule.Quotient.mk_eq_zero _

include hs in
theorem exactOn_chart (h : ∀ m, g (f m) = 0) : X.ExactOn s.chart f.hom g.hom ↔ ∀ n, g n = 0 → ∃ (i : ℕ) (m : M), f m = s.val ^ i • n :=
  (exactOn_iff_surjOn h).trans <| (surjOn_chart (toKer f g h) hs).trans <| by simp [toKer, Subtype.ext_iff, LinearMap.codRestrict]

theorem disjoint_supp_iff (M : X.Mod) [Module.Finite X.A M] :
    Disjoint S (X.supp M) ↔ ∃ I, X.Homog I ∧ Disjoint S (X.zeros I) ∧ ∀ a ∈ I, ∀ m : M, a • m = 0 :=
  ⟨fun h => ⟨Module.annihilator X.A M, inferInstance, by rwa [← supp_eq_zeros], fun _ => Module.mem_annihilator.1⟩,
    fun ⟨_, _, d, h⟩ => d.mono_right (supp_subset_zeros fun a ha => Module.mem_annihilator.2 (h a ha))⟩

theorem injOn_iff_ideal [IsNoetherianRing X.A] [Module.Finite X.A M] :
    X.InjOn S f.hom ↔ ∃ I, X.Homog I ∧ Disjoint S (X.zeros I) ∧ ∀ a ∈ I, ∀ m, f m = 0 → a • m = 0 :=
  injOn_iff_disjoint.trans ((ker f).disjoint_supp_iff.trans (by simp))

theorem surjOn_iff_ideal [Module.Finite X.A N] :
    X.SurjOn S f.hom ↔ ∃ I, X.Homog I ∧ Disjoint S (X.zeros I) ∧ ∀ a ∈ I, ∀ n, ∃ m, f m = a • n :=
  surjOn_iff_disjoint.trans <| (coker f).disjoint_supp_iff.trans <| by
    simp only [(Submodule.Quotient.mk_surjective _).forall, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]

theorem exactOn_iff_ideal [IsNoetherianRing X.A] [Module.Finite X.A N] (h : ∀ m, g (f m) = 0) :
    X.ExactOn S f.hom g.hom ↔ ∃ I, X.Homog I ∧ Disjoint S (X.zeros I) ∧ ∀ a ∈ I, ∀ n, g n = 0 → ∃ m, f m = a • n :=
  (exactOn_iff_surjOn h).trans <| (surjOn_iff_ideal (toKer f g h)).trans <| by simp [toKer, Subtype.ext_iff, LinearMap.codRestrict]

theorem coherent_of_surjOn (h : X.SurjOn .univ f.hom) (hM : X.Coherent M) : X.Coherent N := hM.of_null_coker f.hom ((surjOn_univ f).1 h)

theorem coherent_of_injOn [IsNoetherianRing X.A] (h : X.InjOn .univ f.hom) (hN : X.Coherent N) : X.Coherent M :=
  hN.of_null_ker f.hom (null_submodule.1 ((injOn_univ f).1 h))

theorem coherent_of_exactOn [IsNoetherianRing X.A] (h : X.ExactOn .univ f.hom g.hom) (hM : X.Coherent M) (hP : X.Coherent P) :
    X.Coherent N := by
  have : X.Coherent (g.hom.ker.map f.hom.range.mkQ) := Null.coherent <| null_submodule.2 <| by
    rintro _ ⟨n, hn, rfl⟩
    exact mem_torsion_iff_forms.2 fun x => (N.exists_form_of_deg (S := f.hom.range) (T := g.hom.ker)
      (fun _ m _ => (x.exact_iff.1 (h x trivial)).2 m) hn).imp fun _ => .imp_right (Submodule.Quotient.mk_eq_zero _).2
  have : X.Coherent g.hom.ker := Coherent.of_exact (f := (f.hom.range.mkQ.submoduleMap g.hom.ker).ker.subtype)
    ((hM.of_surjective _ f.hom.surjective_rangeRestrict).of_injective
      (g.hom.ker.subtype.restrict fun _ h => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h))
      fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext_iff.1 h :))) this (LinearMap.exact_subtype_ker_map _)
  exact this.of_exact hP g.hom.exact_subtype_ker_map

end RamanujanBound.Variety.Mod
