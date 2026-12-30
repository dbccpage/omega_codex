import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Integers.Cover
open Filter Galois Probe
variable {L K : Lin} [World L] [HasCopies L] [World K] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) {A : L.Sub Unit} (a : N.field A)
  (φ : Ext L K) (keeps : φ.Keeps) (swaps : (Neutral : Class K).HasSwaps)
include a keeps swaps

theorem symmetric_map : Probe.Symmetric Neutral fun z => φ (N.act z A) := fun u n g z Y y => by
  have := φ.neBot_copies keeps swaps
  have key z : ∀ᶠ c : Copy K L in φ.copies, rk (members (fun z => φ (N.act z A)) g z ⊓ Y) = rk (members (N.act · A) g z ⊓ c Y) := by
    filter_upwards [φ.eventually_dom Y, φ.eventually_dom (φ (members (N.act · A) g z)), φ.eventually_fix (members (N.act · A) g z)] with c y x e
    rw [← e, ← c.emb.map_inf x y, c.emb.rk_eq (c.dom.inf x y)]; simp [φ.map_perm]
  obtain ⟨c, d, e, e'⟩ := ((φ.eventually_dom Y).and ((key z).and (key (z · * u)))).exists
  have m k := N.field.perm_mem (g k) (N.act.mem (z k) a)
  have k := N.act.constants_le (c.neutral d y)
  rw [e, e', ← (N.act u).rk_eq (N.field.inf (N.field.pi m) k), PHom.map_inf _ (N.field.pi m) k, PHom.map_pi _ m, N.act.const u (c.neutral d y)]
  simp [PartialFieldEmb.map_perm, N.act.mem, a]

variable (gen : fieldOf (N.act · A) = N.field)
include gen

theorem exists_map : ∃ N' : Cover (Θ.map φ.weak) Z, N'.field (φ A) ∧ ∀ z, N'.act z (φ A) = φ (N.act z A) := by
  obtain ⟨ρ, act⟩ := exists_acts (A := fun z => φ (N.act z A)) (φ.continuous.comp (N.act.continuous a)) (.id Z)
    fun u => mem_symmetries (N.symmetric_map a φ keeps swaps u)
  have mem : N.field ≤ (fieldOf fun z => φ (N.act z A)).preimage φ.toFieldEmbedding :=
    gen.ge.trans (fieldOf_le.2 ⟨fun _ _ _ n => constants_le_fieldOf _ (φ.neutral_iff.2 n), fieldOf_self fun z => φ (N.act z A)⟩)
  have comm {ι : Type} [Finite ι] {X : L.Sub ι} u (x : N.field X) : ρ u (φ X) = φ (N.act u X) :=
    fieldOf_ext ((ρ u).comp (φ.toFieldEmbedding.toPartialFieldEmb _) mem) (φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) gen.le gen.le
      (fun n => (ρ.const u (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (N.act.const u n)).symm)
      (fun z => (act u z).trans (congrArg (φ ·) (N.act.mul_apply z u a))) (gen.ge x)
  have le : (Θ.map φ.weak).field ≤ fieldOf fun z => φ (N.act z A) := fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => mem (N.le (Θ.mem t))⟩
  let M : Above (Θ.map φ.weak) Z := ⟨_, ρ, le, fun u t => (comm u (N.le (Θ.mem t))).trans (congrArg (φ ·) (N.act_theta u t))⟩
  refine ⟨⟨M, fun g p h => N.faithful g p fun ι _ X x => φ.eq_iff.1 ((comm g x).symm.trans (h ι _ (mem x))), fun {ι _ X} x h => ?_⟩, mem a, (comm · a)⟩
  obtain ⟨H, E, -, e⟩ := (Theory.out L).compositum (fun _ : Unit => N.galExt) (fun _ => φ.toFieldEmbedding.toPartialFieldEmb _) (Θ.map φ.weak).field
    (fun _ => Integers.rich Θ.constants_le) fun _ => (fieldOf_le (F := (Θ.map φ.weak).field.preimage φ.toFieldEmbedding)).2
      ⟨fun _ _ _ n => (Θ.map φ.weak).constants_le (φ.neutral_iff.2 n), (Θ.map φ.weak).mem⟩
  have same (g : H) : M.field ≤ agree (E g) (ρ (g.1 ())) := by
    refine fieldOf_le.2 ⟨fun _ _ X n => ?_, fun z => ?_⟩
    · obtain ⟨m, e⟩ := E.fixed_iff.1 ((Θ.map φ.weak).constants_le n)
      exact ⟨⟨m, ρ.constants_le n⟩, (e g).trans (ρ.const _ n).symm⟩
    · have m := N.act.mem z a
      exact ⟨⟨SubField.sup_right (SubField.mem_iSup () ⟨_, m, rfl⟩), mem m⟩, (e g () m).trans (comm _ m).symm⟩
  exact E.fixed_iff.2 ⟨(same 1 x).1.1, fun g => (same g x).2.trans (h _ (g.1 ()).2)⟩

theorem exists_large_extension_with_probes (fin : FiniteHeight (N.act · A)) (inj : Function.Injective (N.act · A)) :
    ∃ (K' : Lin) (_ : World K') (_ : Large K') (ψ : Ext K K') (b : Bounds Z) (b' : Bounds .line), ψ.Keeps ∧ b'.Lipschitz ∧
      Rich b Neutral (fun z => ψ (φ (N.act z A))) ∧ Rich b' Neutral fun t => ψ (φ (Θ.A (Flow.line.pos t))) := by
  obtain ⟨K₁, _, ψ₁, k₁, _⟩ := GaussianFoundations.Large.exists_large (φ.weak.primes Θ.primes) swaps
  obtain ⟨N', a', act⟩ := N.exists_map a (ψ₁.comp φ) (k₁.comp keeps) Large.swaps gen
  have fin' : FiniteHeight (N'.act · (ψ₁.comp φ A)) := fin.imp fun _ h z => by
    simp only [act]; rw [Ext.bdl_iff, Ext.ht_eq _ (h z).1]; exact h z
  obtain ⟨θ, -, code⟩ := N'.exists_classes a' fun u u' e => inj (by simpa only [act, Emb.eq_iff] using e)
  obtain ⟨K₂, _, ψ₂, k₂, s, all⟩ := CodesHaveTestExtension.out K₁
  obtain ⟨b, rich, -⟩ := all θ (code a' fin') fin' (Set.eq_univ_of_forall fun u => by
    simp only [act]; exact mem_symmetries (N.symmetric_map a _ (k₁.comp keeps) Large.swaps u))
  simp only [act] at rich
  obtain ⟨K₃, _, ψ₃, b', k₃, s, lip, isRich_field₂⟩ := (Θ.map (ψ₂.comp (ψ₁.comp φ)).weak).exists_rich_extension₂ (s Large.swaps)
  obtain ⟨K₄, _, ψ₄, k₄, large⟩ := GaussianFoundations.Large.exists_large ((ψ₃.comp (ψ₂.comp (ψ₁.comp φ))).weak.primes Θ.primes) s
  exact ⟨K₄, _, large, ψ₄.comp (ψ₃.comp (ψ₂.comp ψ₁)), b, b', k₄.comp (k₃.comp (k₂.keeps.comp k₁)), lip,
    rich.map (ψ₄.comp ψ₃) fun _ => (Ext.neutral_iff _).2, isRich_field₂.map ψ₄ fun _ => ψ₄.neutral_iff.2⟩

end GaussianFoundations.Integers.Cover
