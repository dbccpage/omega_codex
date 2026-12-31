import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.UniversalProperty
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.ExtendedReesRing
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Blowing
open Function Variety Algebra
variable {k ι : Type} [Field k] {_ : DecidableEq ι} {X Y : Variety k} {z : ι → X.Point}

theorem integral_cut {J P : Ideal X.A} [X.Homog J] [P.IsPrime] (le : J ≤ P) {x : X.Point} (hx : J ≤ x.ideal)
    (h : ∀ x ∈ X.zeros J, ∀ r ∈ P, ∃ b ∉ x.ideal, b * r ∈ J) : (X.cut J).Integral := by
  have : (P.map (X.cutMap J).ring).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime le
  refine .of_prime ((X.range_pt_cut J).ge hx).choose ((X.cut J).core (P.map (X.cutMap J).ring)) <| null_submodule.1 <|
    ((X.cut J).O.sub _).null_iff.2 <| Set.eq_empty_of_forall_notMem fun y => notMem_supp.2 fun m => ?_
  obtain ⟨r, hr, e⟩ := (Ideal.mem_map_iff_of_surjective (X.cutMap J).ring Ideal.Quotient.mk_surjective).1 (core_le m.2)
  obtain ⟨b, n, hb⟩ := h _ ((X.range_pt_cut J).le ⟨y, rfl⟩) r hr
  refine ⟨(X.cutMap J).ring b, fun m => n ((X.ideal_pt_cut J y).ge m), Subtype.ext ?_⟩
  exact (congrArg (_ * ·) e).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hb)

variable [X.Projective]

theorem flatOn_of_lifts [Y.Projective] (q : Map Y X) [q.Linear] {S : Set Y.Point} (h : ∀ y ∈ S, LiftsAt q.ring y.ideal) : q.FlatOn S :=
  q.flatOn_of_stalks fun y m => (h y m).flat <| RingHom.FinitePresentation.of_finiteType.1 <|
    .of_comp_finiteType (f := algebraMap k X.A) ((congrArg _ q.alg.comp_algebraMap).mpr (RingHom.finiteType_algebraMap.2 inferInstance))

namespace Rees
variable (R : Rees z)

omit [X.Projective] in
theorem isRees : IsRees (fun i => (z i).ideal) R.map.ring fun i => (R.f i).val where
  regular i := .of_ne_zero (R.ne_zero i)
  dvd := R.dvd
  induction base add f t := R.ring_induction base add (Sum.forall.2 ⟨f, fun j => t _ _ (R.mem j) _ (R.eq j)⟩)
  lift g s reg dvd := by
    choose v e using fun j => dvd _ _ (R.mem j)
    exact (R.hom g s v reg e).imp fun _ h => ⟨h.1, h.2.1⟩

local instance : FinitePresentation k X.A := FinitePresentation.of_finiteType.1 inferInstance

variable (c : ∀ i (x : X.Point), z i ≤ x → ∃ y, x ≤ y ∧ Nonempty (Equations k (fun i => (z i).ideal) y.ideal)) {i : ι}
include c

theorem exists_vertex [Subsingleton ι] {x : X.Point} (l : z i ≤ x) : ∃ φ : R.W.A →+* x.ideal.ResidueField, (∀ a, φ (R.map.ring a) = 0 ↔ a ∈ x.ideal) ∧
    φ (R.f i).val = 0 ∧ ∀ d, ∀ r ∈ R.W.deg d, (R.e d).2 i ≠ 0 → φ r = 0 := by
  obtain ⟨y, le, ⟨E⟩⟩ := c i x l
  replace l (j) : z j ≤ x := Subsingleton.elim i j ▸ l
  obtain ⟨φ, hπ, hf, ht, -⟩ := R.isRees.exists_hom E (algebraMap _ x.ideal.ResidueField) (fun c n => by simpa using mt (@le c) n) 0
    (fun j n => (n ((l j).trans le)).elim) 0 fun j => by simpa using l _ (E.mem j)
  have zero (j) : φ (R.t j).val = 0 := by
    obtain ⟨c, n, m⟩ := R.isRees.exists_mul_mem E (RingHom.ker φ).toAddSubmonoid (fun _ _ => (RingHom.ker φ).mul_mem_left _) (fun j _ => ht j)
      ((l _).trans le) (R.mem j) (R.eq j)
    simpa [hπ, mt (@le c) n] using m
  exact ⟨φ, by simp [hπ], hf i, fun d r hr => R.induction hr (by simp) (by simp) (by simp +contextual) (by simp [hf]) (by simp [zero])⟩

variable [Fintype ι]

omit [X.Projective] in
theorem equations (w : R.W.Point) (h : (R.f i).val ∈ w.ideal) :
    ∃ y : X.Point, w.ideal.comap R.map.ring ≤ y.ideal ∧ Nonempty (Equations k (fun i => (z i).ideal) y.ideal) := by
  have : X.Homog (w.ideal.comap R.map.ring) := .of_mod <| X.O.homog_of_proj fun g a m => by
    rw [Ideal.mem_comap, ← X.O.proj_comm R.W.O R.map.ring (e := R.map.deg) (fun _ _ e => by simpa using congrArg R.e e) fun _ _ => R.map.map_mem]
    exact R.W.O.proj_mem_of_mem (S := w.ideal) m _
  exact (c i _ ((R.exceptional i).le_pt.2 h)).imp fun y h => ⟨(le_core.2 le_rfl).trans h.1, h.2⟩

omit [X.Projective] in
theorem equations_cut (w : (R.W.cut (.span {(R.f i).val})).Point) :
    ∃ y : X.Point, w.ideal.comap ((R.W.cutMap _).ring.comp R.map.ring) ≤ y.ideal ∧ Nonempty (Equations k (fun i => (z i).ideal) y.ideal) := by
  have := R.equations c (i := i) _ ((R.W.range_pt_cut _).le ⟨w, rfl⟩ (Ideal.subset_span rfl))
  rwa [ideal_pt_cut] at this

theorem smooth {w : R.W.Point} (h : IsSmoothAt k (R.map.pt w).ideal) : IsSmoothAt k w.ideal := by
  rw [isSmoothAt_iff, ← R.map.alg.comp_algebraMap]
  by_cases! n : ∀ i, (R.f i).val ∉ w.ideal
  · exact (isSmoothAt_iff.1 ((R.map.isSmoothAt_comap w).2 h)).comp (R.isRees.smooth_away n)
  · obtain ⟨y, l, ⟨E⟩⟩ := R.equations c w n.choose_spec
    exact R.isRees.smooth E l

theorem smooth_cut (i : ι) : (R.W.cut (.span {(R.f i).val})).SmoothAlong ⊥ := fun w _ => by
  obtain ⟨y, l, ⟨E⟩⟩ := R.equations_cut c w
  rw [isSmoothAt_iff, ← (R.map.comp (R.W.cutMap _)).alg.comp_algebraMap]
  exact R.isRees.smooth_cut E (i := i) l

theorem integral (n : ∀ i, (z i).ideal ≠ ⊥) (i : ι) : (R.W.cut (.span {(R.f i).val})).Integral := by
  obtain ⟨y, l, ⟨E⟩⟩ := c i _ le_rfl
  obtain ⟨P, _, hf, -, hP⟩ := R.isRees.exists_generic E (i := i) l
  obtain ⟨w, e⟩ := R.surjective n (z i)
  refine integral_cut (P := P) (x := w) (by simp [hf]) (by simpa using (R.exceptional i).le_pt.1 e.ge) fun w hw r hr => ?_
  obtain ⟨y, le, ⟨E⟩⟩ := R.equations c w (hw (Ideal.subset_span rfl))
  simpa [Ideal.mem_span_singleton] using R.isRees.dvd_of_generic E (i := i) le (hw (Ideal.subset_span rfl)) (fun M h => hP M fun c n => h c (mt (@l c) n)) hr

variable [Subsingleton ι]

theorem flat_centre (i : ι) : (R.exceptional i).toCentre.FlatOn .univ := flatOn_of_lifts _ fun w _ =>
  have ⟨_, l, ⟨E⟩⟩ := R.equations_cut c w
  R.isRees.smooth_centre E (i := i) l

theorem conical [PerfectField k] (i : ι) : (R.exceptional i).toCentre.Conical := fun x => by
  have l : z i ≤ (X.cutMap _).pt x := (X.range_pt_cut _).le ⟨x, rfl⟩
  obtain ⟨y, le, ⟨E⟩⟩ := c i _ l
  obtain ⟨φ, hπ, hf, zero⟩ := R.exists_vertex c l
  replace hπ (a) : φ (R.map.ring a) = 0 ↔ (X.cutMap _).ring a ∈ x.ideal := (hπ a).trans (SetLike.ext_iff.1 (X.ideal_pt_cut _ x) a)
  let q := (R.exceptional i).toCentre
  let ψ : (R.W.cut (.span {(R.f i).val})).A →+* _ := Ideal.Quotient.lift _ φ ((Ideal.span_singleton_le_iff_mem (RingHom.ker φ)).2 hf)
  have hψ : ∀ a, ψ (q.ring a) = 0 ↔ a ∈ x.ideal := Ideal.Quotient.mk_surjective.forall.2 hπ
  let F := (R.W.cut (.span {(R.f i).val})).cut (x.ideal.map q.ring)
  let θ : F.A →+* _ := Ideal.Quotient.lift _ ψ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ψ)).2 fun a => (hψ a).2)
  have := RingHom.ker_isPrime θ
  refine ⟨RingHom.ker θ, this, ?_, fun w e => le_of_forms ?_⟩
  · have H : LiftsAt q.ring ((RingHom.ker θ).comap (Ideal.Quotient.mk _)) :=
      R.isRees.smooth_centre E (i := i) fun a m => le ((X.ideal_pt_cut _ x).ge ((hπ a).1 m))
    refine LiftsAt.regular (A := F.A) k H.quotient (RingHom.ext fun c => congrArg (Ideal.Quotient.mk _) (q.alg.commutes c)) (bot_unique ?_)
    rintro ⟨a⟩ m
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hψ a).1 m)
  · rintro ⟨d, _, _, ⟨r, hr, rfl⟩, rfl⟩ m
    by_cases h : (R.e d).2 i = 0
    · obtain ⟨a, ha, rfl⟩ := R.exists_base hr fun j => Subsingleton.elim i j ▸ h
      have ha := (X.cutMap (z i).ideal).map_mem ha
      exact (hπ a).2 (e.le ((q.mem_pt ha).2 ((Map.mem_pt _ (q.map_mem ha)).2 m)))
    · exact zero d r hr h

end Rees
end RamanujanBound.Blowing
