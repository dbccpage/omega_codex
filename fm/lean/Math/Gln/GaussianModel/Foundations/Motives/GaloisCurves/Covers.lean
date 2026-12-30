import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places TopologicalSpace
variable {L : Lin} [World L] {Θ Θ' : Integers.Theta L} {Z Z' : Flow} (N : Cover Θ Z) (M : Cover Θ Z')

theorem eq_of_act {u u' : Z} (p : Z.pos u = Z.pos u') (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → N.act u X = N.act u' X) : u = u' :=
  mul_inv_eq_one.1 (N.faithful _ (by simp [p]) fun ι _ X m => by rw [N.act.mul_apply _ _ m, h ι X m]; simp [m])

structure Restricts (q : Onto Z Z') : Prop where
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X ↔ N.field X ∧ ∀ u, q u = 1 → N.act u X = X
  act {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X → ∀ u, M.act (q u) X = N.act u X

structure SameField (Θ Θ' : Integers.Theta L) : Prop where
  field : Θ'.field = Θ.field
  act (u t) : Θ.cover.act u (Θ'.A t) = Θ'.A (t + Flow.line.pos u)

def SameField.cover (h : SameField Θ Θ') (N : Cover Θ Z) : Cover Θ' Z :=
  ⟨⟨N.field, N.act, h.field ▸ N.le, fun u t => (N.apply_eq Θ.cover.toAbove (u' := Z.toLine u) rfl (h.field.le (Θ'.mem t))).trans (h.act _ t)⟩,
    N.faithful, fun m k => h.field.ge (N.fixed m k)⟩

theorem SameField.symm (h : SameField Θ Θ') : SameField Θ' Θ :=
  ⟨h.field.symm, fun u t => (Θ'.cover.apply_eq (h.cover Θ.cover).toAbove rfl (h.field.ge (Θ.mem t))).trans (Θ.cover.act_theta u t)⟩

variable [HasCopies L]

theorem exists_restricts (le : M.field ≤ N.field) : ∃ q, Restricts N M q := by
  have (u : Z) : ∃ z : Z', Z'.pos z = Z.pos u ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → M.act z X = N.act u X := by
    obtain ⟨g, e⟩ := M.facts.conjugate (M.act (Z'.real (Z.pos u))) ((N.act u).restrict le) (SitedFieldEmbedding.id L).toPoint (SitedFieldEmbedding.id L).toPoint
      fun _ _ _ => N.apply_eq M.toAbove (Z'.pos_real _).symm
    exact ⟨g * Z'.real (Z.pos u), by simp [Z'.mem_ker.1 g.2], fun m => (M.act.mul_apply _ _ m).trans (e m).symm⟩
  choose r pos act using this
  let f : Z →ₜ* Z' := ⟨.mk' r fun u u' => eq_of_act M (by simp [pos]) fun _ _ X m => by
    rw [M.act.mul_apply _ _ m, act _ (M.act.mem _ m), act _ m, act _ m, N.act.mul_apply _ _ (le m)], continuous_iff_ultrafilter.2 fun u l h => by
    have t := (Z.continuous_pos.tendsto u).mono_left h
    obtain ⟨z, -, (k : Tendsto r l _)⟩ := (Z'.isCompact_preimage_pos (isCompact_closedBall (Z.pos u) 1)).ultrafilter_le_nhds' (l.map r)
      (by simpa [preimage, pos] using t (Metric.closedBall_mem_nhds _ one_pos))
    rwa [eq_of_act M (u := z) (u' := r u) (tendsto_nhds_unique ((Z'.continuous_pos.tendsto z).comp k) (by simpa [Function.comp_def, pos]))
      fun _ _ X m => tendsto_nhds_unique (((M.act.continuous m).tendsto z).comp k)
        (by simpa only [Function.comp_def, act _ m] using ((N.act.continuous (le m)).tendsto u).mono_left h)] at k⟩
  refine ⟨⟨f, fun z => ?_, pos⟩, ⟨fun m => ⟨le m, fun u (e : r u = 1) => by rw [← act _ m, e, M.act.one_apply m]⟩, fun h => ?_⟩, fun m u => act u m⟩
  · obtain ⟨u, -, (e : f u = _)⟩ := M.facts.subgroup (H := (Z.ker.map f.1).subgroupOf Z'.ker) (g := ⟨z * (r (Z.real (Z'.pos z)))⁻¹, by simp [pos]⟩)
      ((Z.isCompact_ker.image f.continuous).isClosed.preimage continuous_subtype_val) fun _ _ X m h =>
        (M.galExt.fixed_iff.1 (N.fixed (le m) fun g p => (act g m).symm.trans (h ⟨r g, (pos g).trans p⟩ ⟨g, p, rfl⟩))).2 _
    exact ⟨u * Z.real (Z'.pos z), by rw [map_mul, e]; exact inv_mul_cancel_right ..⟩
  · exact N.facts.intermediate M.le le h.1 fun g k => h.2 g (M.faithful _ ((pos g).trans g.2) fun ι _ X m => (act g m).trans (k ι X m))

theorem exists_quotient (q : Onto Z Z') : ∃ M, Restricts N M q := by
  let f := Z.toQuotient q.hom.toMonoidHom.ker (isClosed_singleton.preimage q.hom.continuous) fun u (h : q u = 1) => by simp [← q.pos_hom, h]
  have ker u : f u = 1 ↔ q u = 1 := Flow.toQuotient_eq_one
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  obtain ⟨r, e⟩ := q.exists_comp (.ofHom f) fun u => (ker u).2
  refine ⟨⟨⟨M.field, M.act.comp r.hom, M.le, fun u t => (M.act_theta _ t).trans (by rw [r.pos_hom])⟩, q.surjective.forall.2 fun g p h => ?_, fun m h => M.fixed m ?_⟩,
    by simp only [mem, ker, implies_true], fun m u => (congrArg (M.act · _) (e u)).trans (act u m)⟩
  · exact (ker g).1 ((e g).symm.trans (M.faithful _ ((r.pos_hom _).trans p) h))
  · exact f.surjective.forall.2 fun g p => (congrArg (M.act · _) (e g)).symm.trans (h (q g) ((q.pos_hom g).trans p))

theorem exists_compositum {α : Type} [Countable α] {Z : α → Flow} (N : ∀ a, Cover Θ (Z a)) : ∃ (Z' : Flow) (M : Cover Θ Z'), ∀ a, (N a).field ≤ M.field := by
  obtain ⟨Ω, ⟨G, _, _, _, _, _, ⟨E⟩⟩, h⟩ := LowTwists.closure Θ Θ.cover.toAbove
  have le a : (N a).field ≤ Ω := by
    have e (F : SubField L) : F.image (.id L) = F := le_antisymm (by rintro _ _ _ ⟨_, m, rfl⟩; exact m) fun _ _ _ m => ⟨_, m, rfl⟩
    have := h L (.id L) (N a).field
    rw [e, e] at this; exact this ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨(N a).galExt⟩⟩
  choose A m _ _ gen using fun a => (N a).exists_generator
  choose e d using fun a => exists_dense_seq (Z a)
  obtain ⟨Z', M, -, h⟩ := exists_cover_mem Θ.cover.toAbove E fun x : α × ℕ => le x.1 ((N x.1).act.mem (e x.1 x.2) (m x.1))
  exact ⟨Z', M, fun a => gen a ▸ fieldOf_le.2 ⟨M.act.constants_le, fun z =>
    (d a).induction_on z ((M.field.closed _).preimage ((N a).act.continuous (m a))) fun n => h (a, n)⟩⟩

variable [Sheaves L] [Places L]

theorem le_fieldOf {B : L.Sub Unit} (m : N.field B) (f : FiniteHeight (N.act · B)) (n : ¬Neutral B) : Θ.field ≤ fieldOf (N.act · B) := by
  obtain ⟨Ω, c⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨A, a, -, i, -⟩ := N.exists_generator
  obtain ⟨θ, -, h⟩ := N.exists_classes a i
  exact ((theorem3 Θ).between (h m f) ⟨1, by simpa [m]⟩ c).1

variable {N M} {q : Onto Z Z'} (r : Restricts N M q) {v : L.Place}
include r

omit [HasCopies L] in
theorem Restricts.period {u} (h : u ∈ N.act.periods v) : q u ∈ M.act.periods v := fun ι _ B m => r.act m u ▸ h ι B (r.mem.1 m).1

theorem Restricts.lift {z} (h : z ∈ M.act.periods v) : ∃ u ∈ N.act.periods v, q u = z := by
  obtain ⟨u, rfl⟩ := q.surjective z
  have : CompactSpace (q.hom.toMonoidHom.ker.subgroupOf Z.ker) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (q.hom.continuous.comp continuous_subtype_val)).isCompact
  obtain ⟨g, e⟩ := (subExt N.galExt (q.hom.toMonoidHom.ker.subgroupOf Z.ker)).conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (N.act u) (Integers.point v) (Integers.point v)
    fun ι _ X m => by
      rw [fixedBy_apply] at m
      have m := r.mem.2 ⟨m.1, fun g e => m.2 ⟨g, by simp [← q.pos_hom, e]⟩ e⟩
      exact r.act m u ▸ h ι X m
  exact ⟨g.1.1⁻¹ * u, fun ι _ B m => by simpa [m] using show _ = val v (N.act g.1.1 _) from e (N.act.mem g.1.1⁻¹ m), by simp [show q g.1.1 = 1 from g.2]⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
