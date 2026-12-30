import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.ProductSlopes
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.OptimalExistence
import Gln.GaussianModel.Foundations.ChargedBits.SitePermutations

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Equiv Filter
variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι]

variable (L) in
structure Start extends Germ L where
  κ : Type
  [fintype : Fintype κ]
  T : Letters κ
  B : ℝ
  z : Site → GaussianFoundations.Flag (L.Sub κ)
  neutral (s u) : Neutral (z s u)
  scores (s) : (z s).LawSupportedIn (.Icc (-B) B)
  obeys (s) : Obeys T (z s)
  semistable (s) : Semistable (z s)
  orthogonal {s r} (u) : s ≠ r → bias (z s) (z r u) = 0
  lives (s u) : toGerm.Lives {s} (z s u)
  emb_z (σ s u) : (θ σ).emb (z s u) = z (σ.1 s) u

attribute [instance] Start.fintype

namespace Start
variable (W : Start L) {I J : Finset Site} {X : L.Sub ι}

abbrev task : Task := ⟨W.rules 0 0, rfl, W.κ, W.T, W.B⟩

def Lives (I : Finset Site) : Class L := W.toGerm.Lives I ⊓ ⨅ s ∉ I, (W.semistable s).unbiased

variable {W}

theorem lives_iff : W.Lives I X ↔ W.toGerm.Lives I X ∧ ∀ s ∉ I, bias (W.z s) X = 0 := by simp [Lives, Semistable.unbiased]

theorem lives_mono (h : W.Lives I X) (l : I ⊆ J) : W.Lives J X := lives_iff.2 ⟨Germ.lives_mono h.1 l, fun s m => (lives_iff.1 h).2 s (mt (@l s) m)⟩

theorem lives_emb (h : W.Lives I X) (σ) : W.Lives (I.image σ.1) ((W.θ σ).emb X) := lives_iff.2 ⟨Germ.lives_emb h.1 σ,
  σ.1.surjective.forall.2 fun s m => (bias_emb X _ (W.emb_z σ s)).trans ((lives_iff.1 h).2 s (mt (Finset.mem_image_of_mem _) m))⟩

theorem keeps (h : W.Lives I X) : Disjoint J I → Subring.closure (W.gen J) ≤ stabilizerSubring X := Germ.keeps h.1

theorem gen_le (I) : Subring.closure (W.gen I) ≤ ends (Bdl ⊓ W.Lives I) := fun _ m => (Germ.gen_le I m).imp fun _ ⟨g, b, l⟩ =>
  ⟨g, b, lives_iff.2 ⟨l, fun s n => (bias_graph g fun u => g.sends.2 (Germ.keeps (W.lives s u) (by simpa) m)).trans (W.semistable s).mean⟩⟩

variable (W)

theorem exists_approximationWithFlags : ∃ A : Flagged W.task, Err A.L 0 ∧ A.Good ∧ (∀ s u, 0 ≤ dg (fun _ => 0) (A.F.y s u)) ∧ ‖A.F.y base‖ ^ 2 = ‖W.z base‖ ^ 2 := by
  have z s u : W.Lives {s} (W.z s u) := lives_iff.2 ⟨W.lives s u, fun r m => W.orthogonal u (by simpa using m)⟩
  obtain ⟨C, mem⟩ : ∃ C : Class L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X ↔ ∃ I, W.Lives I X :=
    ⟨_, Class.iSup_apply (Monotone.directed_le fun _ _ l _ _ _ h => lives_mono h l)⟩
  choose k fin e using fun g => exists_swaps g (· ∈ finitary) (one_mem _) fun s t _ _ _ => mul_mem ⟨_, swap_fix s t⟩
  let π (σ : finitary) := restrictEmb C (W.θ σ).emb fun h => let ⟨_, l⟩ := mem.1 h; mem.2 ⟨_, lives_emb l σ⟩
  have ev {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (g : Perm Site) (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      ∀ᶠ J in atTop, π ⟨_, fin g J⟩ X = π σ X :=
    (eventually_ge_atTop I).mono fun J m => C.incl_eq_iff.1 (Germ.emb_congr l.1 fun s i => (e g J s (.inl (m i))).trans (h s i).symm)
  choose p hp using fun g => exists_emb (l := atTop) (fun J => π ⟨_, fin g J⟩) fun X =>
    let ⟨I, l⟩ := mem.1 (C.incl_mem X); ⟨_, ev g ⟨_, fin g I⟩ l fun s m => e g I s (.inl m)⟩
  have eq {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} {g : Perm Site} (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      C.incl (p g X) = (W.θ σ).emb (C.incl X) := let ⟨_, a, b⟩ := ((hp g X).and (ev g σ l h)).exists; congr(C.incl $(a.symm.trans b))
  have ex (g : Perm Site) (I : Finset Site) : ∃ σ : finitary, ∀ s ∈ I, σ.1 s = g s := ⟨⟨_, fin g I⟩, fun s m => e g I s (.inl m)⟩
  have fix {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (l : W.Lives I (C.incl X)) (g : Perm Site) (h : ∀ s ∈ I, g s = s) : p g X = X := by
    simpa using eq (g := g) 1 l fun s m => (h s m).symm
  choose supp lives using fun (ι : Type) (_ : Finite ι) (X : C.lin.Sub ι) => mem.1 (C.incl_mem X)
  let _ : Sited C.lin := ⟨p, fun X => fix (lives _ _ X) 1 fun _ _ => rfl, fun g h X => by
    obtain ⟨τ, b⟩ := ex h (supp _ _ X)
    obtain ⟨σ, a⟩ := ex g ((supp _ ‹_› X).image τ.1)
    have y := eq τ (lives _ _ X) b
    rw [← C.incl_eq_iff, eq σ (y ▸ lives_emb (lives _ _ X) τ) a, y, ← Auto.emb_mul, ← map_mul]
    exact eq _ (lives _ _ X) fun s m => (a _ (Finset.mem_image_of_mem _ m)).trans (congrArg g (b s m)),
    fun X => ⟨_, Finset.countable_toSet _, fix (lives _ _ X)⟩⟩
  let _ := Deg.ofDegrees (L := L)
  let _ : Deg (Degrees.divisors L) C.lin := .comap C.emb
  have sym {ι : Type} [Finite ι] g (X : C.lin.Sub ι) (h : Bdl (C.incl X)) : Bdl (C.incl (p g X)) ∧ ∀ D, deg D (C.incl (p g X)) = deg D (C.incl X) := by
    rw [eq _ (lives _ _ X) (ex g _).choose_spec]; exact ⟨Auto.isBundle_emb _ h, fun D => Auto.deg_emb _ D h⟩
  have : Symmetric C.lin := ⟨fun g X h => (sym g X h).1, fun g D X h => (sym g X h).2 D⟩
  have gr (a : W.ring) : ∃ G : Graph C.lin, IsGraph (C.incl G) a.1 ∧ Bdl (C.incl G) :=
    let ⟨I, m⟩ := W.mem_ring.1 a.2; let ⟨G, g, b, l⟩ := gen_le I m; ⟨C.toLin G (mem.2 ⟨I, l⟩), g, b⟩
  choose G g b using gr
  refine ⟨{
    L := C.lin, graph := G, rep := ⟨W.ring.subtype, g⟩, bd_graph := b
    on_graph := fun {I a} h => ⟨I, le_rfl, I.countable_toSet, fix ((g a).of_ends (gen_le I h)).2⟩
    F := ⟨fun s => restrict C _ fun u => mem.2 ⟨_, z s u⟩,
      fun g s u => let ⟨σ, e⟩ := ex g {s}; C.incl_eq_iff.1 ((eq σ (z s u) e).trans ((W.emb_z σ s u).trans (by rw [e s (by simp)]; rfl))),
      fun s => lawSupportedIn_restrict _ (W.scores s), W.obeys, fun s => (W.semistable s).restrict _,
      fun X => ⟨supp _ ‹_› X, Finset.countable_toSet _, fun s m => (bias_restrict _ X).trans ((lives_iff.1 (lives _ _ X)).2 s m)⟩⟩
    bd_y := fun s u => (W.neutral s u).1
    far := fun X I a h => ⟨supp _ ‹_› X, Finset.countable_toSet _, fun k d => ?_⟩
    swaps := fun s t X => (sends_emb C.emb).1 ((g _).sends.2 fun x m => ?_) },
    fun {_ _ X} h => ?_, ⟨fun ⟨_, x, _, d⟩ => (x.unique (g _) ▸ d :), by unfold Approx.fine; simp⟩, fun s u => ?_, norm_restrict _⟩
  · obtain ⟨σ, e⟩ := ex k⁻¹ (supp _ ‹_› X)
    rw [← sends_emb (perm k⁻¹), perm_inv_perm, ← sends_emb C.emb]
    refine (g a).sends.2 (keeps (eq σ (lives _ _ X) e ▸ lives_emb (lives _ _ X) σ : W.Lives _ (C.incl (p k⁻¹ X))) ?_ h)
    exact Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun s m i => d _ i (by simpa [e s m]))
  · show _ ∈ C.incl (p _ X)
    rw [eq ⟨swap s t, _, swap_fix s t⟩ (lives _ _ X) fun _ _ => rfl]; exact (Auto.mem_emb _).2 m
  · show deg _ (C.incl X) ≤ _; simpa using ht_nonneg (L := L) h
  · show 0 ≤ deg _ (W.z s u); simp [(W.neutral s u).2]

theorem exists_model_with_semistable_flag (units : W.task.HasUnits) : ∃ (L' : Lin) (_ : World L') (_ : TestsBoundedBy.Action (W.rules 0 0) L') (y : GaussianFoundations.Flag (L'.Sub W.κ)),
    (∀ u, Neutral (y u)) ∧ y.LawSupportedIn (.Icc (-W.B) W.B) ∧ Obeys W.T y ∧ Semistable y ∧ ‖W.z base‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  obtain ⟨A, err, good, n, e⟩ := W.exists_approximationWithFlags
  obtain ⟨B, _, opt, le⟩ := ApproximationWithSubspaces.exists_final A good err n
  obtain ⟨ω, _, fin, e'⟩ := ApproximationWithSubspaces.exists_kept opt
  have := fin.pure
  have dense {ι : Type} [Finite ι] := fin.dense_class (ι := ι) Bd ω.bd_val
  have k {ι : Type} [Finite ι] {I a} {X : ω.L.Sub ι} (h : W.task.on I a) (o : On (↑I)ᶜ X) : Sends (ω.graph a) X X := by
    simpa using ω.keeps h o (g := 1) (by simp)
  have z {a D} (h : W.task.mor a D) := (deg_eq_degree dense _ (ω.bd_graph a)).trans ((ω.subDegree_graph_nonpos a _).antisymm (ω.good.mor h))
  have n u := neg_eq_zero.2 (((Exact.err (ω.bd_y base u)).trans_eq (zero_mul _)).antisymm (ApproximationWithSubspaces.IsExact.degree_flagStep_nonneg base u))
  have loc {ι : Type} [Finite ι] := fin.dense_class (ι := ι) Local (ApproximationWithSubspaces.local_val fin.opt)
  let w := toTensorDegreeStructure @dense (ω.exists_packing ω.good units @dense)
  exact ⟨ω.L, w, ⟨.id, fun _ _ => rfl, fun _ => rfl, ω.rep.op, ω.graph, ω.rep.isGraph, ω.on_graph, ω.bd_graph, z, k, ω.swaps, loc⟩, ω.F.y base,
    fun u => ⟨ω.bd_y _ u, n u⟩, ω.F.scores _, ω.F.obeys _, ω.F.semistable _, (e.ge.trans le).trans e'.ge⟩

end Start
end Maass.HardSubspace₂.Condition
