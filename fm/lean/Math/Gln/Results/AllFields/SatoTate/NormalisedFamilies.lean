import Gln.Results.AllFields.SatoTate.Reduction
import Gln.Results.AllFields.SatoTate.SplitCentre

set_option autoImplicit false

open NumberField Filter

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (satI cf)
open AutomorphicRepresentation (Fam)
open Model (Has)
open GeneralLinearForms.MainStatements₂.Sato2 (twist)

theorem s_normal : St_normal := fun B a ε rec L F _ _ k _ σ n ψ A h => by
  obtain ⟨⟨r, m, ρ, s⟩, S⟩ := (B a ε rec L F k σ).sum n ψ A h
  refine ⟨fun ⟨r, m, ρ, s, H⟩ x hx => ?_, fun N => ?_⟩ <;> obtain ⟨p, π, c, rfl⟩ := S r m ρ s
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    obtain rfl := Multiset.mem_singleton.1 hi
    exact (cen_iff (c i)).1 (H i)
  · exact ⟨r, m, ρ, s, fun i => (cen_iff (c i)).2 (N (cf (π i) (p i)) (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩))⟩

theorem s_twists : St_twists := fun B N x ε rec L F _ _ n ψ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := (Field.result.2.2 x ε rec L F).1.1
  have b := B x ε rec L F k σ
  replace N := N x ε rec L F k σ n
  have has {β : Fam F n} : IsNormalised rec β → ∃ A, Has σ β A := fun ⟨r, m, ρ, s, _⟩ => by
    have c i : (ρ i).Cuspidal := s.elim fun _ h => (h.1 i).1
    choose π hπ _ using fun i => (b.forms.bijection _).2 (ρ i) (c i)
    exact ⟨_, (b.forms.sums r m (fun i => (c i).1) π ρ n β hπ).1 s⟩
  have back {P : RamanujanSelberg.Pl k → Prop} (h : ∀ᶠ v in cofinite, P (plE σ v)) : ∀ᶠ w in cofinite, P w :=
    ((plE σ).symm.injective.tendsto_cofinite.eventually h).mono fun w y => (plE σ).apply_symm_apply w ▸ y
  refine ⟨fun h => (has h).elim fun A p => (b.forms.isobaric n ψ).2.2.2 ⟨A, p, fun π m => ⟨0, rfl, (N ψ A p).1 h π m⟩⟩,
    fun h => ((b.forms.isobaric n ψ).2.1.1 h).elim fun A p => ⟨_, (b.frob n ψ A _ p).2 .rfl⟩, fun a ⟨ρ, c, u, r⟩ f => ?_⟩
  obtain ⟨π, d, -⟩ := (b.forms.bijection n).2 ρ c
  have o := b.forms.cuspidal n c.1 π ρ d
  have p := (o.parameters ψ).1 r
  replace u := o.unitary.1 u
  replace f := (b.frob n ψ _ a p).1 f
  obtain ⟨⟨t, ht, one⟩, T, last⟩ := (Joint.result.1.2.2.2.1 k (cf π c.1)).2 u
  have tw (t : ℝ) : satI {normTwist (t * Complex.I) (cf π c.1)} ∘ plE σ =ᶠ[cofinite] twist a t := by
    filter_upwards [(plE σ).injective.tendsto_cofinite.eventually (T t), f] with v y z
    rw [twist, b.q, show satI _ _ = a v from z] at y
    exact y
  have ex (z : ℂ) : ∃ β : Fam F n, Has σ β {normTwist z (cf π c.1)} :=
    (congrArg (fun m => ∃ β : Fam F m, Has σ β {normTwist z (cf π c.1)}) (b.forms.unique n ψ _ p).1).mp (b.forms.exist {normTwist z (cf π c.1)})
  refine ⟨fun t => (ex _).imp fun β q => ⟨(b.cuspidal n β _ q).2 ⟨_, rfl, u.elim fun s h => ⟨_, by simp [h.1], π.cen_twAbs _ h.2⟩⟩, (b.frob n β _ _ q).2 (tw t)⟩,
    ⟨t, (ex _).imp fun β q => ⟨(N β _ q).2 ht, (b.frob n β _ _ q).2 (tw t)⟩, fun t' ⟨β, h, g⟩ => one t' ((has h).elim fun A q => ?_)⟩,
    fun h => (N ψ _ p).2 (last (h.imp (fun ⟨m, pos, e⟩ => ⟨m, pos, back ((e.and f).mono fun v y => ?_)⟩) fun e => back ((e.and f).mono fun v y => ?_)))⟩
  · exact (congrArg Joint.IsNormalised (Dict.isobaric_unique (back (((b.frob n β A _ q).1 g).trans (tw t').symm)))).mp ((N β A q).1 h)
  all_goals exact (show satI _ _ = a v from y.2) ▸ y.1

end SectionsAndComplements.Close.Gb
