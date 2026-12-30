import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Charts
import Gln.GaussianModel.MaassForms.HardSubspace.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace Maass.Anchored.Displacement
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub HardSubspace₂ Equiv

abbrev Graph (Ω : Lin) := Ω.Sub (Unit ⊕ Unit)

variable {Ω : Lin} {α : Type} [Fintype α] {R : ℕ} {ι : Type} [Finite ι] {Θ G : Graph Ω}

def composite : ∀ {n}, (Fin n → Graph Ω) → Graph Ω
  | 0, _ => relOfMat 1
  | _ + 1, G => (G 0).relComp (composite fun i => G i.succ)

theorem composite_mem (P : Class Ω) {n} {G : Fin n → Graph Ω} (h : ∀ i, P (G i)) : P (composite G) := by
  induction n with
  | zero => exact P.relOfMat
  | succ n k => exact P.relComp (h 0) (k fun _ => h _)

theorem map_composite (φ : Hom Ω Ω) {n} (G : Fin n → Graph Ω) : φ (composite G) = composite fun i => φ (G i) := by
  induction n <;> simp [composite, *]

theorem graph_prod {n} (θ : Fin n → Laurent.Op Ω) : (List.ofFn θ).prod.graph = composite fun i => (θ i).graph := by
  induction n <;> simp [composite, Op.graph_one, Op.graph_mul, *]

theorem turn_eq_relImage (X : Ω.Sub Unit) : turn Θ X = Θ.relImage X := by
  ext; simp [mem_turn, Unique.forall_iff]; rfl

theorem turn_mem (P : Class Ω) {X : Ω.Sub ι} (t : P Θ) (x : P X) : P (turn Θ X) := P.pack (P.packAlong t) (P.left x)

variable [Tensor Ω] {T : Partition Ω α}

theorem mix_composite {n} {G : α → Fin n → Graph Ω} (h : ∀ c i, T.Off (G c i)) :
    (T.mix fun c => composite (G c)) = composite fun i => T.mix (G · i) := by
  induction n with
  | zero => exact T.mix_const T.Off.relOfMat
  | succ n k =>
    simp only [composite, ← k (G := fun c i => G c i.succ) fun _ _ => h _ _]
    unfold relComp relSymm
    rw [T.mix_map _ fun c => T.Off.inf (T.Off.comap (composite_mem _ fun _ => h c _)) (T.Off.comap (T.Off.comap (h c 0)))]
    simp only [T.mix_inf, T.mix_comap]

theorem exists_units (h : IsChart G) : ∃ θ : (Laurent.Op Ω)ˣ, θ.1.graph = G :=
  let ⟨_, u, e⟩ := Op.exists_unit h.isPacking
  ⟨u.unit, e⟩

theorem exists_emb (h : IsPacking Θ) : ∃ φ : Emb Ω Ω, ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), φ X = turn Θ X := by
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit h
  exact ⟨Op.turnEmb u, fun _ _ _ => rfl⟩

theorem turn_of_indep (h : IsPacking Θ) {X : Ω.Sub ι} (i : Indep Θ X) : turn Θ X = X := by
  refine eq_of_le_of_rk_le (fun x m => ?_) (rk_turn h X).ge
  obtain ⟨θ, -, rfl⟩ := Op.exists_unit h
  obtain ⟨v, k, rfl⟩ := Op.mem_turn_graph.1 m
  exact Op.apply_mem i.symm k

theorem isChart_turn (h : IsPacking Θ) (c : IsChart G) : IsChart (turn Θ G) :=
  let ⟨φ, e⟩ := exists_emb h
  e _ G ▸ c.map φ.toHom

theorem isChart_mix {G : α → Graph Ω} (h : ∀ c, IsChart (G c)) (o : ∀ c, T.Off (G c)) : IsChart (T.mix G) :=
  ⟨by simp [← T.mix_map _ o, (h _).total], by simp [← T.mix_comap, (h _).injective]⟩

theorem isMixture_iff {g : α → Laurent.Op Ω} {f : Laurent.Op Ω} (o : ∀ c, T.Off (g c).graph) : IsMixture T g f ↔ f.graph = T.mix fun c => (g c).graph := by
  refine ⟨fun h => (eq_of_le_of_rk_le (T.mix_le_iff'.2 fun c x m => ?_) (by simp [T.rk_mix o])).symm, fun h c x m => ?_⟩
  · obtain ⟨m, k⟩ := Lin.Sub.mem_inf.1 m
    rw [← Sum.elim_comp_inl_inr x] at m ⊢
    exact Op.rel_graph.2 ((h c _ (mem_pow.1 k (.inl ()))).trans (Op.rel_graph.1 m))
  · refine (Op.rel_graph (w := fun _ => g c (x ()))).1 (h ▸ T.inf_le_mix _ c (Lin.Sub.mem_inf.2 ⟨Op.rel_graph.2 rfl, mem_pow.2 ?_⟩))
    rintro (_ | _)
    exacts [m, Op.apply_mem (o c c).symm m]

theorem exists_mixture {g : α → Laurent.Op Ω} (o : ∀ c, T.Off (g c).graph) : ∃ f, IsMixture T g f := by
  simp [isMixture_iff o, Op.exists_graph, ← T.mix_map _ o, ← T.mix_comap]

variable (Q : Partition Ω (Perm (Fin R))) (U : Ω.Sub Unit) {θ : Fin R → Fin R → Graph Ω}

def total (θ : Fin R → Fin R → Graph Ω) : Graph Ω := Q.mix fun π => composite fun i => θ i (π i)

def displacement (θ : Fin R → Fin R → Graph Ω) : ℝ := dist (turn (total Q θ) U) U

variable {Q U}

theorem off_prod {θ : Fin R → Fin R → Laurent.Op Ω} (o : ∀ i j, Q.Off (θ i j).graph) (π : Perm (Fin R)) :
    Q.Off (List.ofFn fun i => θ i (π i)).prod.graph := graph_prod (Ω := Ω) _ ▸ composite_mem _ fun _ => o _ _

theorem graph_eq_total {θ : Fin R → Fin R → Laurent.Op Ω} {Ψ} (o : ∀ i j, Q.Off (θ i j).graph)
    (h : IsMixture Q (fun π => (List.ofFn fun i => θ i (π i)).prod) Ψ) : Ψ.graph = total Q fun i j => (θ i j).graph := by
  simp only [(isMixture_iff (off_prod o)).1 h, graph_prod, total]

theorem displacement_map (φ : Emb Ω Ω) (q : ∀ π, φ (Q π) = Q π) (u : φ U = U) (θ) :
    (displacement Q U fun i j => φ (θ i j)) = displacement Q U θ := by
  have : Q.image φ = Q := Partition.ext q
  rw [displacement, displacement, ← φ.dist_eq (turn (total Q θ) U), map_turn, u]
  simp only [total, Q.map_mix, this, map_composite]

theorem displacement_mix {θ : α → Fin R → Fin R → Graph Ω} (q : Q.In T.Off) (u : T.Off U) (o : ∀ c i j, T.Off (θ c i j)) :
    (displacement Q U fun i j => T.mix (θ · i j)) = ∑ c, rk (T c) * displacement Q U (θ c) := by
  have t c : T.Off (total Q (θ c)) := q.mix fun _ => composite_mem _ fun _ => o c _ _
  have : (total Q fun i j => T.mix (θ · i j)) = T.mix fun c => total Q (θ c) := by
    unfold total
    rw [Partition.mix_comm q]
    exact congrArg _ (funext fun π => (mix_composite fun c i => o c i (π i)).symm)
  simp only [displacement, turn_eq_relImage]
  rw [← T.dist_mix_left (fun c => T.Off.relImage (t c) u) u, T.mix_relImage t fun _ => u, T.mix_const u, this]

theorem displacement_tables {S : Set Site} {P : Fin R → Set Site} {T : Fin R → Partition Ω α} {Θ : Fin R → Graph Ω}
    {X : Fin R → Fin R → α → Graph Ω} {d : ℝ} (q : Q.In (On S)) (u : On S U) (x : ∀ i j c, On S (X i j c)) (off : ∀ i, Disjoint (P i) S)
    (apart : Pairwise fun i i' => Disjoint (P i) (P i')) (t : ∀ i, (T i).In (On (P i))) (p : ∀ i, IsPacking (Θ i)) (o : ∀ i, On (P i) (Θ i))
    (h : ∀ c : Fin R → α, (displacement Q U fun i j => X i j (c i)) = d) :
    (displacement Q U fun i j => turn (Θ i) ((T i).mix (X i j))) = d := by
  let θ (s : Finset (Fin R)) (c : Fin R → α) i j := if i ∈ s then turn (Θ i) ((T i).mix (X i j)) else X i j (c i)
  suffices ∀ s c, displacement Q U (θ s c) = d by simpa [θ] using this .univ fun i => (T i).exists_ne_bot.choose
  intro s
  induction s using Finset.induction with
  | empty => simpa [θ] using h
  | insert k s n ih =>
    intro c
    have on c i j : On (P k)ᶜ (θ s c i j) := by
      unfold θ; split_ifs with m
      · have d := apart (ne_of_mem_of_not_mem m n).symm
        exact turn_mem _ (On.compl (o i) d) (((t i).subset d.subset_compl_left).mix fun _ => On.compl (x ..) (off k))
      · exact On.compl (x ..) (off k)
    have fix {ι : Type} [Finite ι] {Z : Ω.Sub ι} (z : On (P k)ᶜ Z) := turn_of_indep (p k) (On.indep_compl (o k) z)
    have q π := On.compl (q π) (off k)
    have u := On.compl u (off k)
    obtain ⟨φ, e⟩ := exists_emb (p k)
    have := displacement_mix (θ := fun a => θ s (Function.update c k a)) (fun π => (t k).off (q π)) ((t k).off u) fun _ _ _ => (t k).off (on ..)
    simp only [ih, Partition.mean_const] at this
    rw [← this, eq_comm, ← displacement_map φ (fun π => (e ..).trans (fix (q π))) ((e ..).trans (fix u))]
    congr 1; funext i j
    obtain rfl | ne := eq_or_ne i k
    · simp [θ, n, e]
    · have a a : θ s (Function.update c k a) i j = θ s c i j := by simp [θ, ne]
      simp only [a, e, (T k).mix_const ((t k).off (on c i j)), fix (on c i j)]
      simp [θ, ne]

end Maass.Anchored.Displacement
