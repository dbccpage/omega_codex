import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Main

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function
open GeneralLinearForms.Unique (pre)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)

set_option maxHeartbeats 800000 in
theorem conjugate (carry : St_carry) (mot : St_motivic) (real : St_realise) (blocks : St_blocks) (torus : St_torus) (tate : St_tate) (plus : St_plus) (dn : St_down)
    {D : Datum} (all : All D) (k : Fld) [NumberField k] : Conjugate D k := fun n ρ L q F rigid ℓ _ σ R A B c K geo mat part par max => by
  have I := all k
  obtain ⟨i1, i2, i3, generic, -⟩ := s_generic k
  have := generic.td
  have := F.finite
  obtain ⟨γ, g⟩ := s_gal D k c
  have tied := (s_exists k n ℓ σ R D I geo).2 A B ρ c γ mat part par g
  obtain ⟨r, j', δ, cl, val, sj, up, qr, ker⟩ := s_fibre s_generic D k n ρ L q c γ F g
  have hr (w) : ∀ a : L, w (c a) = c (r w a) := (cl (r w)).2.le rfl
  obtain ⟨Q, Γ₁, ι, im, inj, op, hil, onto, memQ⟩ := tate D k L c γ r g (fun s => (F.components.1 s).elim fun y h => (sj y).elim fun u h' => ⟨δ u, by rw [← qr, h', h]⟩) hr
  have mo := mot k n ℓ σ R D c γ ρ I g geo tied
  obtain ⟨m, τ, mτ, tor⟩ := torus D all k n ρ L q c γ Q F g mo im
  obtain ⟨ρ', sum', mo', eig', proj⟩ := blocks D k n m ρ τ
  obtain ⟨π, sπ, πz, π2⟩ := proj γ
  obtain ⟨A₁, B₁, alg, rfl, part₁, par₁⟩ := real D k I m τ mτ
  obtain ⟨T, geoT, -, matT⟩ := (I.reciprocity.2 k c ℓ σ).galois A₁ alg
  have tiedT := (s_exists k _ ℓ σ T D I geoT).2 A₁ B₁ τ c γ matT part₁ par₁ g
  obtain ⟨R', geo', val', ph⟩ := plus k n ℓ σ R _ T geo geoT
  have tied' : Tied σ R' γ ρ' := (tied.and tiedT).mono fun v h z f => by rw [eig', ph, h.1 z f, h.2 z f]
  obtain ⟨K', max'⟩ := (I.law k ℓ σ.toRingHom _ R' geo').exists_group
  obtain ⟨G, b⟩ := big k n ℓ σ R K max
  obtain ⟨G', b'⟩ := big k _ ℓ σ R' K' max'
  obtain ⟨j, sj₀, memj, fitj⟩ := dn I.law k n ℓ σ R _ T R' K K' G G' geo geo' val' max max' b b'
  obtain ⟨L', q', F'⟩ := s_field D k I _ ρ'
  have := bigGroup G
  have := bigGroup G'
  choose z fz using I.sums.frobenius
  choose x mem fit using fun v => exists_fits b' g (fz v)
  let X (v : RamanujanSelberg.Pl k) : G' := ⟨(x v, γ (z v)), mem v⟩
  obtain ⟨S, -⟩ := core s_generic s_dense s_near s_artin (s_step s_generic s_near) (s_fibre s_generic) (s_sum s_generic) satoTateEquidistribution_holds level s_limit s_over s_classes (s_align s_tw)
    GeneralLinearForms.Unique.t_same I F' g geo' tied' max' b' fz mem fit
  obtain ⟨-, p, e, agr, -, rel, u, b₀, hu, tu⟩ := core s_generic s_dense s_near s_artin (s_step s_generic s_near) (s_fibre s_generic) (s_sum s_generic) satoTateEquidistribution_holds level s_limit s_over s_classes (s_align s_tw)
    GeneralLinearForms.Unique.t_same I F g geo tied max b fz (x := j ∘ X) (fun v => memj (X v)) fun v h => fitj (X v) (fit v h)
  obtain ⟨ε, η, tor', sign⟩ := tor ρ' sum' (mo' mo mτ) (pre (down _) ι.toMonoidHom.range) fun u w h => show u.val.2 ∈ Set.range ι ↔ _ from h ▸ memQ w
  have := secondGL
  have := secondU
  have : CompactSpace K' := isCompact_iff_compactSpace.1 max'.prop.2
  have : CompactSpace G' := isCompact_iff_compactSpace.1 b'.closed.isCompact
  have := compact_image (ρ'.prod γ)
  have : IsTopologicalGroup (image (ρ'.prod γ)) := subGroup _
  have eY : (j'.comp π) ∘ (toImage (ρ'.prod γ) ∘ z) = toImage ρ ∘ z := funext fun v => Subtype.ext (by
    change (j' (π (toImage _ (z v)))).val = _
    rw [πz, (val _).1]
    rfl)
  refine ⟨p, e, (carry _ ⟨G'⟩ ⟨image (ρ'.prod γ)⟩ ⟨AbsGaloisGroupOf k⟩ Γ₁ n K (image ρ) Gal(L/k) (down _) (down _) j (j'.comp π) X (toImage (ρ'.prod γ) ∘ z) r p q e u b₀ ι ε η S sj₀ (fun w => ?_)
    (fun w => (qr _).trans (congrArg r ((val _).2.trans (π2 w)))) (fun y h => ?_) hu (tu.mono fun v h => h.trans (congrArg _ (congrArg Subtype.val (congrFun eY v)).symm))
    (by rw [← eY] at rel; exact rel) inj op hil onto tor' sign rigid).imp fun _ h => ⟨agr, h⟩⟩
  · exact (agr.gal _ _).2 ((cl _).2 ▸ (b.mem _ _).1 (memj w) _ ((cl _).1.isOpen.mem_nhds rfl))
  · obtain ⟨w, hw, rfl⟩ := ker y h
    obtain ⟨w', rfl⟩ := sπ w
    exact ⟨w', (π2 w').symm.trans ((val _).2.symm.trans hw), rfl⟩

end MainClauses.ArithmeticGeometry.Name
