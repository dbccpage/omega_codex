import Gln.GaussianModel.Foundations.LargeExtensions.Roots.AlgebraicallyClosed
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Defs
import Gln.GaussianModel.Foundations.Galois.NormalBasis.FactorExchange
import Gln.GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {K N : SubField Ω}

theorem hasSwaps_of_swaps {P : Class Ω} (h : K.Swaps ⊤) (l : K.toClass ≤ P) : P.HasSwaps := fun g R c f ι _ X ε p => by
  obtain ⟨Θ, m, o, k, d⟩ := h g R c f (X := X) trivial ε p
  have top : packBase Θ = ⊤ := eq_of_le_of_rk_le le_top (by simp [k.rk_base])
  obtain ⟨θ, e, -⟩ := (Limit.carries_iff (G := Θ) (X := (⊤ : Ω.Sub Unit)) (Y := ⊤)).1
    ⟨by simp [k.packs.map_fst, top], k.target, k.functional, k.injective, rfl⟩
  exact ⟨θ, Θ, _, l m, o, e, fun x => by simp [mem_turn, e, ← funext_iff], d⟩

variable [Complete Ω] [Theory]

theorem exists_compositum [Tensor Ω'] [Complete Ω'] (E : GalExt K N G) (r : K.Rich) (σ : PartialFieldEmb N Ω') (F : SubField Ω')
    (h : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → F (σ X)) : ∃ (H : Subgroup (Unit → G)) (E' : GalExt F (F ⊔ σ.range) H),
      IsClosed (H : Set (Unit → G)) ∧ ∀ {ι : Type} [Finite ι] (h : H) (i) {X : Ω.Sub ι}, N X → E' h (σ X) = σ (E (h.1 i) X) := by
  have := (Theory.out Ω).compositum (I := Unit) (fun _ => E) (fun _ => σ) F (fun _ => r) fun _ => h
  rwa [iSup_const] at this

variable [SecondCountableTopology G] {j : SitedFieldEmbedding L Ω} (E : GalExt ((neutralSubfield L).image j) N G) (s : (Neutral : Class L).HasSwaps)
include s

section
variable (closed : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N (j X) → ∀ g, E g (j X) = j X)
include closed

theorem exists_action : letI M := j.range ⊔ N
    ∃ ρ : Action G M.lin, ρ.fixed = j.range.preimage M.incl ∧
      ∀ {ι : Type} [Finite ι] (g) {X : M.lin.Sub ι}, N (M.incl X) → M.incl (ρ g X) = E g (M.incl X) := by
  have r := (rich_neutrals_of_hasSwaps s).image j
  have := exists_compositum E r ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N) j.range fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩
  rw [show ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N).range = N by ext; simp [PartialFieldEmb.range_apply]] at this
  obtain ⟨H, E', c, e⟩ := this
  let f : G →* Unit → G := Pi.constMonoidHom Unit G
  have cf : Continuous f := continuous_pi fun _ => continuous_id
  have all g : g ∈ H.comap f := ((Theory.out Ω).facts E r).subgroup (c.preimage cf) fun ι _ X x h => by
    obtain ⟨Y, -, rfl⟩ := E'.fixed_iff.2 ⟨SubField.sup_right x, fun k => (e k () x).trans (h _ k.2)⟩
    exact closed x g
  refine ⟨E'.action.comp (f.codRestrict H all) (cf.subtype_mk _), ?_, fun g X x => (E'.incl_action ..).trans (e _ () x)⟩
  rw [← E'.fixed_action]; ext
  simp only [Action.fixed_apply]
  exact ⟨fun h k => h (k.1 ()), fun h _ => h _⟩

theorem exists_extension_of_compositum_degrees (R : ∀ (M : Lin) [Sited M] [Degrees M], Ext L M → Prop)
    (H : ∀ {M : Lin} [Tensor M] [Complete M] [MeasurableSpace G] [BorelSpace G] {ρ : Action G M} {u : Label M G} {T} {i : SitedFieldEmbedding L M} {N : SubField M},
      u.In (On T) → ρ.Normal u → ρ.fixed = i.range → T.Countable → u.In N.toClass → i.range ⊔ N = ⊤ →
      (∀ {ι : Type} [Finite ι] {X : M.Sub ι}, N X → On Tᶜ X → ∃ Y, Neutral Y ∧ i Y = u.integral (ρ · X)) →
      ∃ (_ : Degrees M) (_ : Invariant M) (φ : Ext L M), φ.toEmb = i.toEmb ∧ R M φ ∧ N.toClass ≤ Neutral ∧
        ∀ {ι κ : Type} [Finite ι] [Finite κ] (D E) {S} {X' X : M.Sub ι} {Y' Y : M.Sub κ},
          On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y → Rules D E X' X Y' Y) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), R L' φ ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X := by
  borelize G
  have r := (rich_neutrals_of_hasSwaps s).image j
  have := exists_action E s closed
  set M := j.range ⊔ N
  obtain ⟨ρ, fix, act⟩ := this
  obtain ⟨i, e⟩ := M.incl.exists_lift j fun _ _ X => M.range_incl.ge (SubField.sup_left (j.range_self X))
  have range : j.range.preimage M.incl = i.range := by ext; simp only [SubField.preimage_apply, SitedFieldEmbedding.range_apply, ← e, Emb.eq_iff]
  obtain ⟨u, T, -, n⟩ := (Theory.out Ω).exists_normal E r Set.countable_empty
  obtain ⟨u, rfl⟩ := Label.exists_image (u := u) M.incl.toEmb fun V => M.exists_incl (SubField.sup_right (n.mem V))
  have o : u.In (On T) := fun V => M.incl.on_iff.1 (n.on V)
  have gen : i.range ⊔ N.preimage M.incl = ⊤ := by
    have k {F : SubField Ω} (l : F ≤ M) : (F.preimage M.incl).image M.incl = F :=
      ((SubField.gc _).l_u_le F).antisymm fun _ _ X x => by obtain ⟨Y, rfl⟩ := M.exists_incl (l x); exact ⟨Y, x, rfl⟩
    rw [← SubField.preimage_image (F := _ ⊔ _) M.incl, (SubField.gc _).l_sup, ← range, k le_sup_left, k le_sup_right]
    exact top_unique fun _ _ X _ => M.incl_mem X
  obtain ⟨_, _, φ, q, keeps, l, rules⟩ := H (ρ := ρ) (N := N.preimage M.incl) o
    (fun g V v => M.incl.eq_iff.1 ((act g (n.mem V)).trans (n.normal g v))) (fix.trans range) n.countable n.mem gen fun x off => by
      obtain ⟨Y, y, h⟩ := ((Theory.out Ω).normalFacts r n).direct_image x (M.incl.on off)
      exact ⟨Y, y, M.incl.eq_iff.1 ((e Y).trans (h.trans (((hasImage ρ o off).image M.incl).congr (act · x)).eq))⟩
  let _ : World M.lin :=
    { exists_packing ι _ _ := let ⟨Φ, p, k⟩ := World.exists_packing (L := L) ι; ⟨φ Φ, p.hom φ.toHom, φ.neutral_iff.2 k⟩
      deg_tens D E _ _ _ x y p q := (rules D E x x y y (.refl p) (.refl q)).tens
      slopes_tens D E _ _ _ _ _ x' x y' y p' p q' q l l' := have h := rules D E x' x y' y ⟨p', p, l⟩ ⟨q', q, l'⟩; ⟨h.span, h.slopes⟩ }
  refine ⟨M.lin, inferInstance, φ, M.toLin.restrict le_sup_right, keeps, hasSwaps_of_swaps (K := (neutralSubfield L).image i) (ρ.swaps ?_ ?_) ?_,
    fun x => l (show N (M.incl (M.toLin _)) by rwa [SubField.incl_toLin (SubField.sup_right x)]), fun X => ?_⟩
  · exact (fix.trans range).ge.trans' ((SubField.gc i).monotone_l le_top)
  · exact fix.trans range ▸ (SubField.Swaps.of_hasSwaps (k := neutralSubfield L) s).image i
  · rintro ι _ _ ⟨X, x, rfl⟩; exact q ▸ φ.neutral_iff.2 x
  · rw [q, ← e]; exact SubField.toLin_incl _

end

include E in
theorem exists_extension_roots_neutral : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X :=
  exists_extension_of_compositum_degrees E s (fixed_of_mem E s) (fun _ _ _ φ => φ.Keeps) fun o n f c => exists_rules o n f c

omit s in
instance hasRoots : HasRoots where
  out {L Ω _ _ _ K N G _ _ _ _ _ _} E σ s r h := by
    obtain ⟨Ω', _, _, j, τ, e⟩ := ((Theory.out Ω).facts E r).extend σ
    obtain ⟨H, E', c, -⟩ := exists_compositum E r τ ((neutralSubfield L).image j) fun ι _ X x => ⟨σ X, h ι X x, (e x).symm⟩
    have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
    have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set (Unit → G))
    obtain ⟨L', _, φ, t, k, s', n, q⟩ := exists_extension_roots_neutral E' s
    have m ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : N X) : ((neutralSubfield L).image j ⊔ τ.range) (τ X) := SubField.sup_right ⟨X, x, rfl⟩
    exact ⟨L', _, φ, t.comp τ m, k, s', fun x => n (m x), fun x => by rw [PartialFieldEmb.comp_apply, e x, q]⟩

end GaussianFoundations.Roots
