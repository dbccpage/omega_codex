import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Conjugation
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ExactFrobenius
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Adeles
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.PrimeIdeles

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open GaussianFoundations.Ideles (Place Onto pnorm primeClass U)

variable (F : Type) [Field F] [NumberField F] (ℓ : ℕ)

def IdeleClassesModUnitsAtPrime : Flow := Ideles.quotient (Frobenius.units F ℓ) Frobenius.isCompact_units.isClosed fun _ m => Ideles.pos_of_U (Frobenius.units_le m)

def toZ : Onto F (IdeleClassesModUnitsAtPrime F ℓ) := Ideles.toQuotient ..

variable {F ℓ}

theorem toZ_eq_one {c} : (toZ F ℓ).map c = 1 ↔ c ∈ unitsAt F ℓ := Ideles.toQuotient_eq_one

theorem units_near {V} (o : V ∈ 𝓝 1) : ∀ᶠ p : Nat.Primes in cofinite, ∀ c, ∀ u ∈ unitsAt F p, (toZ F ℓ).map (c * u) / (toZ F ℓ).map c ∈ V :=
  (Motives.eventually_primes_iff.2 (AutomorphicFormDictionary.eventually_unitsAt ((map_continuous (toZ F ℓ).map).tendsto' 1 1 (map_one _) o))).mono fun _ h c u m => by
    rw [← map_div, mul_div_cancel_left]; exact h m

variable (ℓ) in
theorem Maps.exists_norms (m : Maps F) : ∃ n : Norms (toZ F ℓ) (toZ ℚ ℓ), (∀ c, n.bar ((toZ F ℓ).map c) = (toZ F ℓ).map (m.bar c)) ∧
    ∀ c, n.norm ((toZ F ℓ).map c) = (toZ ℚ ℓ).map (m.norm c) := by
  obtain ⟨bar, b⟩ := (toZ F ℓ).exists_factor ((toZ F ℓ).map.comp m.bar) fun c h => toZ_eq_one.2 (m.bar_units _ _ (toZ_eq_one.1 h))
  obtain ⟨norm, n⟩ := (toZ F ℓ).exists_factor ((toZ ℚ ℓ).map.comp m.norm) fun c h => toZ_eq_one.2 (m.norm_units _ _ (toZ_eq_one.1 h))
  obtain ⟨incl, i⟩ := (toZ ℚ ℓ).exists_factor ((toZ F ℓ).map.comp m.incl) fun c h => toZ_eq_one.2 (m.incl_units _ _ (toZ_eq_one.1 h))
  have all := (toZ F ℓ).surjective
  refine ⟨⟨m.two, bar, norm, incl, all.forall.2 (by simp [b, m.bar_bar]), all.forall.2 (by simp [b, m.pos_bar]), all.forall.2 (by simp [n, m.pos_norm]),
    all.forall.2 (by simp [b, n, i, m.incl_norm]), fun t => by simpa [m.incl_real] using i (Ideles.real ℚ t),
    fun V o => (units_near o).mono fun p h 𝔭 𝔮 ne x y => ?_, fun V o => (units_near o).mono fun p h 𝔭 v x y => ?_⟩, b, n⟩
  · obtain ⟨u, k, e⟩ := m.bar_split ne x y
    simpa [b, e] using h (primeClass 𝔮) u k
  · obtain ⟨u, k, e⟩ := m.norm_split x y
    simpa [n, e] using h (primeClass v) u k

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {div : Place F → L.Div} {div₀ : Place ℚ → L.Div} {Z : Flow} {N : Cover Θ Z}

variable (ℓ) in
theorem exists_setup (deg : Module.finrank ℚ F ∣ 2) (ν : Numbers Θ div) (codes : EnoughCodes div) : ∃ S : Setup Θ (toZ F ℓ) div, S.toNumbers = ν :=
  (exists_primeIdealClasses_of_factors (toZ F ℓ) ν.factors).elim fun θ o => ⟨⟨ν, deg, θ, o, o.moves codes fun _ h => Frobenius.units_le (toZ_eq_one.1 h)⟩, rfl⟩

theorem Setup.exists_extension {Y : Flow} {q : Onto F Y} (S : Setup Θ q div) {L' : Lin} [World L'] [Sheaves L'] [Places L'] (φ : Ext L L')
    (ν : Numbers (Θ.map φ.weak) (φ.div <| div ·)) : ∃ S' : Setup (Θ.map φ.weak) q (φ.div <| div ·), S'.toNumbers = ν :=
  (exists_primeIdealClasses_of_factors q ν.factors).elim fun θ o => ⟨⟨ν, S.deg, θ, o, fun g n => (S.moves g n).elim fun _ h => ⟨_, S.ours.isCode_map φ o h.1, mt φ.eq_iff.1 h.2⟩⟩, rfl⟩

variable [HasCopies L] (S : Setup Θ (toZ F ℓ) div)

theorem part_one : (∃ E : GalExt S.field S.LF (IdeleClassesModUnitsAtPrime F ℓ).ker, ∀ g, E g = S.act g) ∧ (∀ᶠ N in covers Θ, S.LF ≤ N.2.field) ∧
    (S.LF ≤ N.field → (S.group N).index = Module.finrank ℚ F ∧ ∀ z, z ∈ S.group N ↔ ∃! c, (z, c) ∈ S.rel N) :=
  ⟨⟨S.galExt, fun _ => rfl⟩, S.eventually_le, fun le => ⟨S.index_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le),
    fun _ => ⟨S.existsUnique_rel le, fun ⟨_, r, _⟩ => S.mem_of_rel (S.field_le_LF.trans le) r⟩⟩⟩

theorem part_three (m : Maps F) : IsGaloisExt Θ.field S.LF ∧ (S.LF ≤ N.field →
    (∀ γ ∉ S.group N, ∀ z c, (z, (toZ F ℓ).map c) ∈ S.rel N → (γ * z * γ⁻¹, (toZ F ℓ).map (m.bar c)) ∈ S.rel N) ∧
    ∀ t, (Z.real t, (toZ F ℓ).map (Ideles.real F t)) ∈ S.rel N) := (m.exists_norms ℓ).elim fun n e =>
  ⟨S.isGalois n, fun le => ⟨fun _ out _ c r => e.1 c ▸ S.conj_rel n le out r, fun t => ((toZ F ℓ).map_real t).symm ▸ S.flow_rel n le t⟩⟩

omit [HasCopies L] in
theorem part_four (m : Maps F) (S₀ : Setup Θ (toZ ℚ ℓ) div₀) : S₀.LF ≤ S.LF ∧
    ∀ {ι : Type} [Finite ι] (c) {X : L.Sub ι}, S₀.LF X → S.act ((toZ F ℓ).map c) X = S₀.act ((toZ ℚ ℓ).map (m.norm c)) X := (m.exists_norms ℓ).elim fun n e =>
  ⟨fun _ _ _ h => (S.norm_act n S₀ h).1, fun c _ h => e.2 c ▸ (S.norm_act n S₀ h).2 _⟩

theorem ht_act (le : S.LF ≤ N.field) {ι : Type} [Finite ι] {X : L.Sub ι} (m : S.LF X) (sizes : ∀ z, ht (N.act z X) = Z.exp z * ht X) (t : Ideles.Idele F) :
    ht (S.act ((toZ F ℓ).map t)⁻¹ X) = Ideles.inorm t * ht X := (S.spread.surjective N ((toZ F ℓ).map t)⁻¹).elim fun z r => by
  rw [← Spread.rel_act r m (le m), sizes, Flow.exp, Spread.rel_pos r, Flow.pos_inv, Onto.pos_map, Ideles.inorm_eq_exp]

theorem exists_level (m : Maps F) (le : S.LF ≤ N.field) {M : ℕ} (n : M ≠ 0) : ∃ (Z' : Flow) (E : Cover Θ Z') (h : Z.Hom Z'), Z'.Lie ∧ Restricts N E h.1 ∧
    ((S.group N).map h.1.1).index = 2 ∧ (∀ z, h z = 1 ↔ ∃ u ∈ U F M, (z, (toZ F ℓ).map u) ∈ S.rel N) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, E.field X ↔ S.LF X ∧ ∀ u ∈ U F M, S.act ((toZ F ℓ).map u) X = X := by
  have closed : IsClosed (↑(Frobenius.units F ℓ ⊔ U F M) : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (Frobenius.isCompact_units.mul Ideles.isCompact_U).isClosed
  have zero c (m : c ∈ Frobenius.units F ℓ ⊔ U F M) := Ideles.pos_of_U (sup_le Frobenius.units_le (Ideles.U_le (one_dvd M)) m)
  obtain ⟨V, o, lie⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) n le_sup_right
  obtain ⟨f, e⟩ := (toZ F ℓ).exists_factor (Ideles.toQuotient _ closed zero).map fun c m => Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_left (toZ_eq_one.1 m))
  let g := f.comp (S.artinHom le)
  let T := g.ker.map (S.group N).subtype
  have sub : T ≤ S.group N := Subgroup.map_subtype_le _
  have mem z : z ∈ T ↔ ∃ u ∈ U F M, (z, (toZ F ℓ).map u) ∈ S.rel N := by
    refine ⟨?_, fun ⟨u, m, r⟩ => ⟨⟨z, S.mem_of_rel (S.field_le_LF.trans le) r⟩,
      (congrArg f (S.art_eq_of_mem_rel le r)).trans ((e u).trans (Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_right m))), rfl⟩⟩
    rintro ⟨z, k, rfl⟩
    obtain ⟨c, eq⟩ := (toZ F ℓ).surjective (S.art N z)
    obtain ⟨v, a, u, b, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 ((e c).symm.trans ((congrArg f eq).trans k)))
    exact ⟨u, b, by simpa [← eq, toZ_eq_one.2 a] using S.rel_artinMap le z.2⟩
  have : T.Normal := ⟨fun z k γ => by
    obtain ⟨u, a, r⟩ := (mem z).1 k
    by_cases i : γ ∈ S.group N
    · exact (mem _).2 ⟨u, a, S.art_eq_of_mem_rel le r ▸ S.artin_conj_of_mem le i (sub k) ▸ S.rel_artinMap le ((conj_mem_iff (S.index le)).2 (sub k))⟩
    · exact (mem _).2 ⟨_, m.bar_level M u a, ((part_three S m).2 le).1 γ i z u r⟩⟩
  have ker : T ≤ Z.ker := fun z k => ((mem z).1 k).elim fun u ⟨a, r⟩ => by simp [Spread.rel_pos r, Ideles.pos_of_U a]
  let h := Z.toQuotient T ((isClosed_fixingSubgroupOfFlow N S.field).isClosedMap_subtype_val _ (isClosed_singleton.preimage (map_continuous g))) ker
  have one z : h z = 1 ↔ z ∈ T := Flow.toQuotient_eq_one ..
  obtain ⟨E, field, act⟩ := N.exists_quotient h
  refine ⟨_, E, h, ⟨_, map_one h ▸ h.isOpenMap.image_mem_nhds ((S.isOpen_group le).isOpenMap_subtype_val.image_mem_nhds ((map_continuous g).tendsto' 1 1 (map_one g) o)),
    fun H k => ?_⟩, ⟨fun _ _ _ m => (field.1 m).1, h.surjective, h.pos_map, act⟩, ?_, fun z => (one z).trans (mem z), fun {_ _ X} => field.trans ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
  · have up {z} (m : h z ∈ H) : ∃ i : z ∈ S.group N, g ⟨z, i⟩ ∈ V := by
      obtain ⟨_, ⟨(y : S.group N), v, rfl⟩, eq⟩ := k m
      obtain ⟨t, (a : g t = 1), b⟩ := (one (y.1⁻¹ * z)).1 (by simp [eq])
      obtain rfl := mul_eq_of_eq_inv_mul b
      exact ⟨(y * t).2, show g (y * t) ∈ V by rwa [map_mul, a, mul_one]⟩
    exact H.eq_bot_iff_forall.2 (h.surjective.forall.2 fun z m => (one z).2 ⟨⟨z, (up m).1⟩,
      (lie (((H.comap h.1.1).subgroupOf _).map g.1) fun _ ⟨y, m, e⟩ => e ▸ (up m).2).le ⟨⟨z, (up m).1⟩, m, rfl⟩, rfl⟩)
  · rw [Subgroup.index_map_eq _ h.surjective fun z k => sub ((one z).1 k), S.index_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le), m.two]
  · have l : S.LF X := mem_of_fixingSubgroupOfFlow le_classField le a fun z k p => b z ((one z).2 ((mem z).2 ⟨1, one_mem _, by simpa,
      fun _ _ X a b => by simpa [phase_eq p, Acts.one_apply, a] using k _ X a b⟩))
    exact ⟨l, fun u k => (S.spread.surjective N _).elim fun z r => (Spread.rel_act r l a).symm.trans (b z ((one z).2 ((mem z).2 ⟨u, k, r⟩)))⟩
  · exact fun ⟨a, b⟩ => ⟨le a, fun z k => ((mem z).1 ((one z).1 k)).elim fun u ⟨k, r⟩ => (Spread.rel_act r a (le a)).trans (b u k)⟩

theorem step_one (codes : EnoughCodes div) (le : S.LF ≤ N.field) {M : ℕ} (n : M ≠ 0) : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, x ∈ Square.selecting Θ.primes div 𝔭 →
    ∀ z, Frob N x z → ∃ u ∈ U F M, (z, (toZ F ℓ).map (primeClass 𝔭 * u)) ∈ S.rel N := by
  let T := Frobenius.units F ℓ ⊔ U F M
  have closed : IsClosed (T : Set (Cl F)) := by rw [Subgroup.mul_normal]; exact (Frobenius.isCompact_units.mul Ideles.isCompact_U).isClosed
  have units : T ≤ U F 1 := sup_le Frobenius.units_le (Ideles.U_le (one_dvd M))
  let q := Ideles.toQuotient T closed fun _ m => Ideles.pos_of_U (units m)
  obtain ⟨A, a, inj⟩ := codes q (Ideles.lie_quotient n le_sup_right) fun c e => units (Ideles.toQuotient_eq_one.1 e)
  obtain ⟨f, e⟩ := (toZ F ℓ).exists_factor q.map fun c m => Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_left (toZ_eq_one.1 m))
  refine (S.exact le e (Ideles.lie_quotient n le_sup_right) a inj).mono fun x h 𝔭 s z fr => ?_
  obtain ⟨u, r, k⟩ := ((toZ F ℓ).surjective.comp (mul_left_surjective (primeClass 𝔭))).exists.1 (h 𝔭 s z fr)
  rw [Function.comp_apply, e, map_mul, mul_eq_left] at k
  obtain ⟨v, m, u, l, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 k)
  exact ⟨u, l, by simpa [toZ_eq_one.2 m] using r⟩

omit [Sheaves L] [Places L] in
theorem exists_compositum {α : Type} [Countable α] {E : α → SubField L} (galois : ∀ a, IsGaloisExt Θ.field (E a)) (small : ∀ a, ∀ᶠ N in covers Θ, E a ≤ N.2.field) :
    ∃ (Z : Flow) (M : Cover Θ Z), M.field = Θ.field ⊔ ⨆ a, E a := by
  obtain ⟨⟨Z, N⟩, (le : ∀ a, E a ≤ N.field)⟩ := (eventually_countable_forall.2 small).exists
  choose G _ _ _ _ _ A using galois
  obtain ⟨H, B, closed, -⟩ := (Theory.out L).compositum (A · |>.some) (fun _ => .refl _) Θ.field (fun _ => rich Θ.constants_le) fun _ _ _ _ m => m
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  simp only [PartialFieldEmb.range_refl] at B
  replace le := sup_le N.le (iSup_le le)
  generalize Θ.field ⊔ ⨆ a, E a = W at B le
  have : (fixingSubgroupOfFlow N W).Normal := ⟨fun z h g => mem_fixers.2 fun _ _ X m n => by
    obtain ⟨k, e⟩ := B.conjugate (.refl _) ((N.act (Z.phase g)).restrict le) fun _ _ X m => (N.act.fixed_apply.1 (N.le_fixed m)).2 _ (Z.pos_phase g)
    rw [map_mul, map_mul, N.act.mul_apply _ _ n, N.act.mul_apply _ _ n, h _ _ ((show N.act (Z.phase g) X = B k X from e m) ▸ B.mem k m) (N.act.mem _ n)]; simp [n]⟩
  obtain ⟨M, mem, -⟩ := N.exists_quotient (Z.toQuotient (fixingSubgroupOfFlow N W ⊓ Z.ker) ((isClosed_fixingSubgroupOfFlow ..).inter Z.isCompact_ker.isClosed) inf_le_right)
  simp only [Flow.toQuotient_eq_one] at mem
  exact ⟨_, M, le_antisymm (fun κ (_ : Finite κ) X m => mem_of_fixingSubgroupOfFlow B.le le (mem.1 m).1 fun g a b => (mem.1 m).2 g ⟨a, b⟩)
    fun _ _ X m => mem.2 ⟨le m, fun g k => phase_eq k.2 ▸ k.1 _ X m (le m)⟩⟩

end Maass.Legs.ReciprocityClassField.ClassField
