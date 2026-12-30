import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology TopologicalSpace

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z Z' : Flow} {ι : Type} [Finite ι] {X : L.Sub ι}

theorem eventually_le_covers (M : Cover Θ Z) : ∀ᶠ N in covers Θ, M.field ≤ N.2.field := mem_iInf_of_mem ⟨Z, M⟩ (mem_principal_self _)

structure Restricts (N : Cover Θ Z) (M : Cover Θ Z') (f : Z →ₜ* Z') : Prop where
  le : M.field ≤ N.field
  surjective : Function.Surjective f
  pos_eq (u) : Z'.pos (f u) = Z.pos u
  act_eq {ι : Type} [Finite ι] (u) {X : L.Sub ι} : M.field X → M.act (f u) X = N.act u X

theorem Restricts.exp_eq {N : Cover Θ Z} {M : Cover Θ Z'} {f} (h : Restricts N M f) (u) : Z'.exp (f u) = Z.exp u := congrArg Real.exp (h.pos_eq u)

theorem Restricts.periods [Sheaves L] [Places L] {N : Cover Θ Z} {M : Cover Θ Z'} {f} (h : Restricts N M f) {v u} (k : u ∈ N.act.periods v) :
    f u ∈ M.act.periods v := fun _ _ _ m => by rw [h.act_eq u m]; exact k _ _ (h.le m)

theorem eq_of_act_eq (N : Cover Θ Z) {u u' : Z} (p : Z.pos u = Z.pos u') (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → N.act u X = N.act u' X) :
    u = u' := mul_inv_eq_one.1 (N.faithful _ (by simp [p]) fun ι _ X m => by rw [N.act.mul_apply _ _ m, h ι X m]; simp [m])

variable [HasCopies L]

theorem exists_restricts (N : Cover Θ Z) (M : Cover Θ Z') (le : M.field ≤ N.field) : ∃ f, Restricts N M f := by
  have ex (u : Z) : ∃ g : Z'.ker, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → N.act u X = M.act (Z'.real (Z.pos u)) (M.act g X) :=
    M.galExt.conjugate (M.act (Z'.real (Z.pos u))) ((N.act u).restrict le) fun _ _ _ m => N.apply_eq M.toAbove (by simp) m
  choose g hg using ex
  let f (u : Z) : Z' := g u * Z'.real (Z.pos u)
  have pos u : Z'.pos (f u) = Z.pos u := by simp [f, Z'.mem_ker.1 (g u).2]
  have act {ι : Type} [Finite ι] u {X : L.Sub ι} (m : M.field X) : M.act (f u) X = N.act u X := by rw [hg u m, M.act.apply_apply _ _ m]
  have mul u u' : f (u * u') = f u * f u' := eq_of_act_eq M (by simp [pos]) fun ι _ X m => by
    rw [act _ m, M.act.mul_apply (f u) _ m, act _ (M.act.mem _ m), act _ m, N.act.mul_apply _ _ (le m)]
  have c : Continuous g := M.galExt.continuous_of fun ι _ X m => by
    have e u : M.galExt (g u) X = M.act (Z'.real (-Z.pos u)) (N.act u X) := by simp [hg u m, m, mul_assoc, Z'.real_neg]
    have k u : M.field (N.act u X) := act u m ▸ M.act.mem _ m
    simp only [e]
    refine continuous_iff_continuousAt.2 fun z => (((M.act.continuous (k z)).comp (f := fun u : Z => Z'.real (-Z.pos u)) (by fun_prop)).tendsto z).congr_dist ?_
    simpa [k] using (tendsto_const_nhds (x := N.act z X)).dist ((N.act.continuous (le m)).tendsto z)
  refine ⟨⟨.mk' f mul, (continuous_subtype_val.comp c).mul (by fun_prop)⟩, le, fun z => ?_, pos, act⟩
  obtain ⟨r, -, s, e⟩ := M.galExt.exists_onto N.galExt ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (by simp) fun _ _ _ ⟨_, m, e⟩ => e ▸ le m
  obtain ⟨h, k⟩ := s ⟨z * (f (Z.real (Z'.pos z)))⁻¹, by simp [pos]⟩
  have : f h = r h := eq_of_act_eq M ((pos _).trans (Eq.trans h.2 (Eq.symm (r h).2))) fun ι _ X m => (act _ m).trans (e h m)
  exact ⟨h * Z.real (Z'.pos z), (mul ..).trans (by simp [this, k])⟩

theorem exists_cover_ge {α : Type} [Countable α] (M : α → Σ Z, Cover Θ Z) : ∃ N : Σ Z, Cover Θ Z, ∀ a, (M a).2.field ≤ N.2.field := by
  obtain ⟨H, E, c, -⟩ := Galois.compositum (fun a => (M a).2.galExt) (fun a => (SitedFieldEmbedding.id L).toPartialFieldEmb (M a).2.field) Θ.field
    (fun _ => Integers.rich Θ.constants_le) fun _ _ _ _ m => m
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : MetrizableSpace (∀ a, (M a).1.ker) := UniformSpace.metrizableSpace
  have : MetrizableSpace H := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨N, e, -⟩ := exists_cover Θ.cover.toAbove E
  exact ⟨⟨_, N⟩, fun a _ _ _ m => e.ge (SubField.sup_right (SubField.mem_iSup a ⟨_, m, rfl⟩))⟩

variable (Θ) in
theorem hasBasis_covers : (covers Θ).HasBasis (fun _ : Σ Z, Cover Θ Z => True) fun M => {N | M.2.field ≤ N.2.field} :=
  have : Nonempty (Σ Z, Cover Θ Z) := ⟨_, Θ.cover⟩
  hasBasis_iInf_principal fun M M' => (exists_cover_ge ![M, M']).imp fun _ h => ⟨fun _ => (h 0).trans, fun _ => (h 1).trans⟩

theorem eventually_covers {P : (Σ Z, Cover Θ Z) → Prop} :
    (∀ᶠ N in covers Θ, P N) ↔ ∃ M : Σ Z, Cover Θ Z, ∀ N : Σ Z, Cover Θ Z, M.2.field ≤ N.2.field → P N := by
  simp only [(hasBasis_covers Θ).eventually_iff, true_and]; rfl

instance : (covers Θ).NeBot := (hasBasis_covers Θ).neBot_iff.2 fun {M} _ => ⟨M, le_refl M.2.field⟩

instance : CountableInterFilter (covers Θ) := ⟨fun S c h => by
  obtain rfl | n := S.eq_empty_or_nonempty
  · simp
  obtain ⟨s, rfl⟩ := c.exists_eq_range n
  choose M _ k using fun n => (hasBasis_covers Θ).mem_iff.1 (h (s n) ⟨n, rfl⟩)
  obtain ⟨N, l⟩ := exists_cover_ge M
  exact (hasBasis_covers Θ).mem_iff.2 ⟨N, trivial, Set.subset_sInter (Set.forall_mem_range.2 fun n _ m => k n ((l n).trans m))⟩⟩

theorem eventually_mem_covers {Ω : SubField L} (cl : IsClosure Θ.field Ω) (m : Ω X) : ∀ᶠ N in covers Θ, N.2.field X := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨_, M, -, h⟩ := exists_cover_mem Θ.cover.toAbove E fun _ : Unit => m
  exact (eventually_le_covers M).mono fun _ l => l (h ())

theorem exists_isClosure (Θ : Integers.Theta L) : ∃ Ω, IsClosure Θ.field Ω := LowTwists.closure Θ Θ.cover.toAbove

theorem eventually_fieldOf_le [Sheaves L] [Places L] {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) :
    ∀ᶠ N in covers Θ, fieldOf A ≤ N.2.field := by
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  by_cases! ne : ∀ z, Neutral (A z)
  · exact .of_forall fun N => fieldOf_le.2 ⟨N.2.act.constants_le, fun z => N.2.act.constants_le (ne z)⟩
  obtain ⟨-, -, -, -, le, -⟩ := h.exists_above ne cl
  obtain ⟨s, d⟩ := exists_dense_seq Z
  filter_upwards [eventually_countable_forall.2 fun n => eventually_mem_covers cl (le (fieldOf_self A (s n)))] with N k
  exact fieldOf_le.2 ⟨N.2.act.constants_le, fun z => d.induction_on z ((N.2.field.closed ι).preimage h.uniformContinuous.continuous) k⟩

end Maass.Legs
