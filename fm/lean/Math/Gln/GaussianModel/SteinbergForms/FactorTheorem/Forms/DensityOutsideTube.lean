import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.PairOrbit
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Commuting
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.EmbeddedTube
import Gln.GaussianModel.SteinbergForms.Model.CentralTranslations

namespace SteinbergForms.Factor.Forms

open SteinbergForms.Lam Filter Topology Set
open GaussianFoundations.Ideles (Place)
open scoped MatrixGroups Pointwise NumberField

noncomputable section

variable [Datum] {V : Set Gd} {O : Set (Fin 2 × Fin 2 → SL(m + 1, ℚ_[ℓ]))} {K : Type} [NontriviallyNormedField K]

variable (V O) in
def Good (U : Finset Gd) (g : Fin 2 → LeafGroup) : Prop := ∀ (g' : Fin 2 → LeafGroup) h, ∃ γ : Fin 2 → Γ,
  (∃ u ∈ U, ∀ k, (LeafGroup.toTranslationGroup (γ k • g' k))⁻¹ * LeafGroup.toTranslationGroup (g k) * u⁻¹ ∈ V) ∧ (fun s : Fin 2 × Fin 2 => Γ.toSL (γ s.1) s.2) * h ∈ O

theorem exists_opens (v : V ∈ 𝓝 1) (o : O ∈ 𝓝 1) : ∃ (ι : Type) (_ : Finite ι) (B : ι → Set (AllPlacesGroup × AllPlacesGroup)), (∀ i, IsOpen (B i) ∧ (B i).Nonempty) ∧
    ∀ (U : Finset Gd) (g g' : G), (∀ i, ∃ u, (LeafGroup.toTranslationGroup (G.toGc u))⁻¹ ∈ U ∧ ∃ γ γ', ((Γ.toG γ * g * u, Γ.toSL γ), (Γ.toG γ' * g' * u, Γ.toSL γ')) ∈ B i) →
      Good V O U ![G.toGc g, G.toGc g'] := by
  obtain ⟨A, a, near⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  obtain ⟨C, c, cover⟩ := exists_compact_toGc near
  let N : Set (AllPlacesGroup × AllPlacesGroup) := {x | (∀ k, (LeafGroup.toTranslationGroup (G.toGc (![x.1, x.2] k).1))⁻¹ ∈ V) ∧ (fun s : Fin 2 × Fin 2 => (![x.1, x.2] s.1).2 s.2) ∈ O}
  have cont (k) : Continuous fun x : AllPlacesGroup × AllPlacesGroup => ![x.1, x.2] k := by fin_cases k; exacts [continuous_fst, continuous_snd]
  have one (k) : ![(1 : AllPlacesGroup), 1] k = 1 := by fin_cases k <;> rfl
  have n : N ∈ 𝓝 1 := (eventually_all.2 fun k => (LeafGroup.continuous_groupInclusion.comp (G.continuous_toGc.comp (cont k).fst)).inv.tendsto' 1 1 (by simp [one]) v).and
    ((continuous_pi fun s : Fin 2 × Fin 2 => (continuous_apply s.2).comp (cont s.1).snd).tendsto' 1 1 (by ext1; simp [one]) o)
  have this (x : AllPlacesGroup × AllPlacesGroup) : ∃ B, (x ∈ B ∧ IsOpen B) ∧ ∀ p ∈ B ×ˢ B, p.1⁻¹ * p.2 ∈ N :=
    (nhds_basis_opens x).prod_self.eventually_iff.1 ((tendsto_fst.inv.mul tendsto_snd) (by simpa using n))
  choose B b small using this
  have k := (G.isProperMap_toGc.isCompact_preimage a).prod c
  obtain ⟨S, all⟩ := (k.prod k).elim_finite_subcover B (b · |>.2) fun x _ => mem_iUnion.2 ⟨x, (b x).1⟩
  refine ⟨S, inferInstance, (B ·), fun x => ⟨(b x).2, _, (b x).1⟩, fun U g g' meets x h => ?_⟩
  choose x' e using fun k => G.toGc_surjective (x k)
  choose η p q using fun k => cover (x k) fun j => h (k, j)
  let y (k) : AllPlacesGroup := (Γ.toG (η k) * x' k, Γ.toSL (η k) * fun j => h (k, j))
  have mem (k) : y k ∈ (G.toGc ⁻¹' A) ×ˢ C := ⟨by simpa [y, e] using p k, q k⟩
  obtain ⟨i, s, inside⟩ := mem_iUnion₂.1 (all (mk_mem_prod (mem 0) (mem 1)))
  obtain ⟨u, w, γ, γ', hit⟩ := meets ⟨i, s⟩
  obtain ⟨r, t⟩ := small i _ (mk_mem_prod hit inside)
  refine ⟨![γ, γ']⁻¹ * η, ⟨_, w, fun k => ?_⟩, ?_⟩
  · have := r k; fin_cases k <;> simpa [y, e, smul_G, mul_assoc] using this
  · convert t using 1; ext1 ⟨k, j⟩; fin_cases k <;> simp [y, mul_assoc]

def finites : Subgroup G := (realFactor.proj.toMonoidHom.comp G.toGc).ker

theorem sl_mem_finites {s : Split D' Scal K} {v} (a : s.IsAt v) (u) : s.sl u ∈ finites := ArchimedeanGroup.toReal_eq_one.2 fun w => by
  rw [show G.realPart (s.sl u) w = 1 from Subtype.ext <| show (realSplit D' lams w).mat (1 + s.single _) = 1 by
    rw [map_add, (a.apart_real w).symm.mat_single]; simp]
  exact one_mem _

def Central (x : Addrˣ) : Prop := ∀ (v : Place F) (s : Split D' Scal (v.adicCompletion F)), s.IsAt v → s.Central x

theorem Central.commute {x : ExtendedGroup} (h : Central x.1) {g} (m : g ∈ finites) : Commute (Gd.mk x) (LeafGroup.toTranslationGroup (G.toGc g)) := by
  rw [← Gd.mk_toGt', ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, Gd.mk_eq_one, commutatorElement_def]
  have one {A : Type} [Ring A] (f : Addr →+* A) (c : Commute (f x.1.1) (f g.1.1)) : f (x * G.toGt g * x⁻¹ * (G.toGt g)⁻¹).1.1 = 1 := by
    change f (x.1.1 * g.1.1 * x.1⁻¹.1 * g.1⁻¹.1) = 1
    rw [map_mul, map_mul, map_mul, c.eq]; simp only [← map_mul]; simp
  have fin (v k) (l : (ℓ : 𝓞 F) ∉ (v : Place F).asIdeal) := one (Addr.fin v k : Addr →+* _) <| by
    obtain ⟨ρ⟩ := nonempty_algEquiv D' l
    obtain ⟨c, e⟩ := h v _ (Split.isAt_ofAlgEquiv k ρ)
    rw [show (Addr.fin v k : Addr →+* _) x.1.1 = algebraMap _ _ c from ρ.injective (by simpa using e)]; exact Algebra.commutes ..
  refine mem_unseen.2 ⟨fun y => ?_, mul_mem (Subgroup.Normal.conj_mem inferInstance _ g.2 x.1) (inv_mem g.2), fun v k l => ⟨1, (fin v k l).trans (map_one _).symm⟩,
    fun v k l => fin v k (ell_notMem_of_addrLevel l)⟩
  refine (congrArg (_ * ·) (one realMat ?c)).trans ((Commute.one_right _).trans (congrArg (· * _) (one realMat ?c).symm))
  ext1 w
  obtain ⟨c, -, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (ArchimedeanGroup.toReal_eq_one.1 m w)
  exact (show Commute (G.realPart g w).1 (realMat x.1.1 w) from e ▸ Matrix.scalar_commute c (.all _) _).symm

theorem finite_pairs {O : Set (AllPlacesGroup × AllPlacesGroup)} (o : IsOpen O) (ne : O.Nonempty) {V : Set G} (v : IsCompact V) :
    ∃ T : Set D'ˣ, T.Finite ∧ ∀ g ∈ V, ∀ g' ∈ V, (∃ (u : finites) (γ γ' : _), ((Γ.toG γ * g * u, Γ.toSL γ), (Γ.toG γ' * g' * u, Γ.toSL γ')) ∈ O) ∨
      ∃ δ ∈ T, Central (g'.1⁻¹ * unitAddr δ * g) := by
  obtain ⟨_, s, at'⟩ := exists_finiteSplit
  let P := s.factor Γ.toSL
  let C : Set (AllPlacesGroup × AllPlacesGroup) := {p | ∀ u ∈ finites, ∀ γ γ', (Γ.diag γ * p.1 * (u, 1), Γ.diag γ' * p.2 * (u, 1)) ∉ O}
  have right {a x y} (m : a ∈ finites) (h : (x, y) ∈ C) : (x * (a, 1), y * (a, 1)) ∈ C := fun u k => by
    simpa only [mul_assoc, Prod.mk_mul_mk, mul_one] using h (a * u) (mul_mem m k)
  have i : Orbits.Invariant Γ.diag P.1 C := ⟨by
      simp only [C, Set.ofPred_forall]
      exact isClosed_biInter fun _ _ => isClosed_iInter fun _ => isClosed_iInter fun _ => o.isClosed_compl.preimage (by fun_prop),
    fun a b _ _ h u m γ γ' => by simpa only [map_mul, mul_assoc] using h u m (γ * a) (γ' * b), fun a _ _ => right (sl_mem_finites at' a)⟩
  have c := v.prod (isCompact_singleton (x := (1 : LocalSL)))
  have proper : C ≠ univ := fun e => ne.elim fun p m => e.ge (Set.mem_univ p) 1 (one_mem _) 1 1 (by simpa only [map_one, one_mul, Prod.mk_one_one, mul_one])
  refine (P.exists_finite i (DirectFactor.mixing _ _) proper (c.prod c)).imp fun T h => ⟨h.1, fun g a g' b => or_iff_not_imp_left.2 fun no => ?_⟩
  have mem : ((g, 1), g', 1) ∈ C := fun u k γ γ' m => no ⟨⟨u, k⟩, γ, γ', by simpa using m⟩
  exact (h.2 ((g, 1), g', 1) ⟨⟨⟨a, rfl⟩, b, rfl⟩, mem⟩).imp fun _ => .imp_right fun near _ t at' =>
    (t.near_iff _).1 (P.near_of_near i (DirectFactor.mixing _ _) proper (t.factor _) near fun u => right (sl_mem_finites at' u) mem)

theorem blind_exists_split_mat_eq_scalar : ∃ (v : Place F) (s : Split D' Scal (v.adicCompletion F)), s.IsAt v ∧ ∀ x ∈ unseen, ∃ c, s.mat x.1 = algebraMap (v.adicCompletion F) _ c := by
  have := SteinbergRankThree.Example.infinite_places F
  obtain ⟨v, ⟨s, h⟩, n⟩ := ((eventually_split D' lams).and (Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)})
    (by simpa using (Fact.out : Nat.Prime ℓ).ne_zero)).eventually_cofinite_notMem).exists
  have a : s.IsAt v := fun r => congrArg norm (h.1 r)
  refine ⟨v, s, a, fun x m => ?_⟩
  obtain ⟨r, e⟩ := (mem_unseen.1 m).2.2.1 v a.notMem (by simpa using n)
  obtain ⟨c, k⟩ := Matrix.mem_range_scalar_of_commute_single (M := s.mat x.1) fun i j _ => by
    have := (a.mat_eq_iff (x := s.single (Matrix.single i j 1) * x) (y := x * s.single (Matrix.single i j 1))).2 (by rw [map_mul, map_mul, e, Algebra.commutes])
    simpa using! this
  exact ⟨c, k.symm⟩

theorem exists_good (v : V ∈ 𝓝 1) (o : O ∈ 𝓝 1) {W : Set (Fin 2 → LeafGroup)} (w : IsCompact W) :
    ∃ (Δ : Finset D'ˣ) (V₀ : Set Gd), IsCompact V₀ ∧ Embeds V₀ ∧ (∀ x ∈ V₀, ∀ g ∈ finites, Commute x (LeafGroup.toTranslationGroup (G.toGc g))) ∧ ∀ V' ∈ 𝓝ˢ V₀, ∃ U : Finset Gd,
      (∀ u ∈ U, ∃ g ∈ finites, LeafGroup.toTranslationGroup (G.toGc g) = u) ∧ ∀ g ∈ W, (∀ δ ∈ Δ, shift (g 0) (g 1) δ ∉ interior V') → Good V O U g := by
  obtain ⟨_, s, at', blind⟩ := blind_exists_split_mat_eq_scalar
  classical
  obtain ⟨ι, _, B, b, good⟩ := exists_opens v o
  have := Fintype.ofFinite ι
  obtain ⟨C, c, sub⟩ : ∃ C : Set G, IsCompact C ∧ ∀ g ∈ W, ∀ k, ∃ x ∈ C, G.toGc x = g k :=
    ⟨_, G.isProperMap_toGc.isCompact_preimage (isCompact_iUnion fun k => w.image (continuous_apply k)), fun g m k =>
      (G.toGc_surjective (g k)).imp fun x e => ⟨mem_iUnion.2 ⟨k, g, m, e.symm⟩, e⟩⟩
  choose T fin pairs using fun i => finite_pairs (b i).1 (b i).2 c
  let f (δ : D'ˣ) (p : G × G) : ExtendedGroup := (G.toGt p.2)⁻¹ * toGt δ * G.toGt p.1
  have eq (δ p) : Gd.mk (f δ p) = shift (G.toGc p.1) (G.toGc p.2) δ := by simp [f, shift]
  let V₀ := ⋃ δ ∈ ⋃ i, T i, (Gd.mk ∘ f δ) '' (C ×ˢ C ∩ {p | Central (p.2.1⁻¹ * unitAddr δ * p.1)})
  have compact : IsCompact V₀ := (finite_iUnion fin).isCompact_biUnion fun δ _ => ((c.prod c).inter_right (by
    simp only [Central, Split.central_iff, ofPred_forall]
    iterate 4 refine isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) (by fun_prop))).image
      (by simp only [Function.comp_def, eq]; fun_prop)
  have central (u) (m : Gd.mk u ∈ V₀) : s.Central u.1 := by
    obtain ⟨δ, -, p, ⟨-, a⟩, e⟩ := mem_iUnion₂.1 m
    have b := blind _ (Gd.mk_eq_one.1 (show Gd.mk ((f δ p)⁻¹ * u) = 1 by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _))
    exact Split.central_iff.2 fun x => mul_inv_cancel_left (f δ p).1 u.1 ▸ (Split.central_iff.1 (a _ s at') x).mul_left (Split.central_iff.1 b x)
  refine ⟨(finite_iUnion fin).toFinset, V₀, compact, embeds_of_central s compact central, fun u m g k =>
    let ⟨δ, _, p, h, e⟩ := mem_iUnion₂.1 m; e ▸ Central.commute (x := f δ p) h.2 k, fun V' near => ?_⟩
  let X := C ×ˢ C ∩ ⋂ δ ∈ ⋃ i, T i, {p : G × G | shift (G.toGc p.1) (G.toGc p.2) δ ∉ interior V'}
  have x : IsCompact X := (c.prod c).inter_right (isClosed_biInter fun δ _ => isOpen_interior.isClosed_compl.preimage (by fun_prop))
  have this (i) := x.elim_finite_subcover (fun a : finites × Γ × Γ => (fun p : G × G =>
    ((Γ.toG a.2.1 * p.1 * a.1.1, Γ.toSL a.2.1), (Γ.toG a.2.2 * p.2 * a.1.1, Γ.toSL a.2.2))) ⁻¹' B i) (fun _ => (b i).1.preimage (by fun_prop)) fun p m => by
      obtain ⟨u, γ, γ', h⟩ | ⟨δ, t, h⟩ := pairs i _ m.1.1 _ m.1.2
      · exact mem_iUnion.2 ⟨(u, γ, γ'), h⟩
      · exact (mem_iInter₂.1 m.2 δ (mem_iUnion.2 ⟨i, t⟩) (subset_interior_iff_mem_nhdsSet.2 near (mem_biUnion (mem_iUnion.2 ⟨i, t⟩) ⟨p, ⟨m.1, h⟩, eq ..⟩))).elim
  choose S all using this
  refine ⟨Finset.univ.biUnion fun i => (S i).image fun a => (LeafGroup.toTranslationGroup (G.toGc a.1.1))⁻¹, fun u m => ?_, fun g m far => ?_⟩
  · obtain ⟨i, -, m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
    exact ⟨_, inv_mem a.1.2, by simp⟩
  choose y a e using sub g m
  convert good _ (y 0) (y 1) fun i => ?_
  · ext k; fin_cases k <;> simp [e]
  obtain ⟨a, n, h⟩ := mem_iUnion₂.1 (@all i (y 0, y 1) ⟨⟨a 0, a 1⟩, mem_iInter₂.2 fun δ t => by simpa [e] using far δ ((Finite.mem_toFinset _).2 t)⟩)
  exact ⟨_, Finset.mem_biUnion.2 ⟨i, by simp, Finset.mem_image_of_mem _ n⟩, _, _, h⟩

end

end SteinbergForms.Factor.Forms
