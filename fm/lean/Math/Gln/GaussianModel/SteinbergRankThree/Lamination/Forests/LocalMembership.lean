import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Edges

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ κ' : Type} [Fintype V] {L : Cuts K (V → Hs) (V → G)} {s : L.Fun}
  {Z : Set (V → G)}

theorem Cuts.only_mem_of_fibres {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] {M : AddSubmonoid L.Fun} (m : MeasurableSet Z) (f : _ → α)
    (a : Measurable f) (b : (Set.range f).Finite) (h : ∀ Y ⊆ Z, MeasurableSet Y → ∀ g₀ ∈ Y, (∀ g ∈ Y, f g = f g₀) → L.only Y s ∈ M) : L.only Z s ∈ M := by
  have k (x) := m.inter (a (measurableSet_singleton x))
  rw [show Z = ⋃ x ∈ b.toFinset, Z ∩ f ⁻¹' {x} by ext; simp, only_biUnion (fun x _ => k x) fun _ _ _ _ _ => by grind, LinearMap.sum_apply]
  refine sum_mem fun x _ => ?_
  obtain e | ⟨g, e⟩ := (Z ∩ f ⁻¹' {x}).eq_empty_or_nonempty
  exacts [by simp [e], h _ Set.inter_subset_left (k x) g e fun _ o => o.2.trans e.2.symm]

theorem Cuts.only_univ_only (m : MeasurableSet Z) (s) : L.only .univ (L.only Z s) = L.only Z s := by rw [only_only .univ m, Set.univ_inter]

namespace Forest

variable {F : Forest V} {c : κ → V → Gt → ℝ} {c' : κ' → V → Gt → ℝ} {u v : V} {ψ φ : Gt → ℝ}

theorem Locally.inf [Finite κ] (h : F.Locally L c s) (k : F.Locally L c' s) (a : ∀ k v, Measurable (c k v)) :
    F.Locally L (fun p : κ × κ' => c p.1 ⊔ c' p.2) s := fun S δ β Z m p l => by
  refine Cuts.only_mem_of_fibres m (fun g => ∀ k, ∃ v ∈ S, β v ≤ c k v (F.addr v (δ v) g)) (by have := F.measurable_addr; fun_prop) (Set.toFinite _)
    fun Y y m g₀ _ e => ?_
  by_cases q : ∀ k, ∃ v ∈ S, β v ≤ c k v (F.addr v (δ v) g₀)
  · exact h S δ β Y m p fun g o => (e g o).mpr q
  refine k S δ β Y m p fun g o b => ?_
  rw [← e g o] at q; push Not at q
  obtain ⟨a, q⟩ := q
  exact (l g (y o) (a, b)).imp fun v h => ⟨h.1, (le_max_iff.1 h.2).resolve_left (q v h.1).not_ge⟩

theorem Locally.of_iSup {α : Sort*} {A : α → L.Sub} (m : s ∈ ⨆ k, A k) (h : ∀ k, ∀ s ∈ A k, F.Locally L c s) : F.Locally L c s :=
  fun S δ β Z a b c => Submodule.iSup_induction A (motive := (L.only Z · ∈ L.missing _ S β)) m (fun k s m => h k s m S δ β Z a b c) (by simp)
    fun _ _ a b => by simpa using add_mem a b

theorem Locally.mono (h : F.Locally L c s) (l : ∀ (u : V → Gt) k, ∃ k', ∀ v, c' k' v (u v) ≤ c k v (u v)) : F.Locally L c' s :=
  fun S δ β Z m p a => h S δ β Z m p fun g z k => let ⟨k', l⟩ := l (fun v => F.addr v (δ v) g) k; (a g z k').imp fun v h => ⟨h.1, h.2.trans (l v)⟩

variable [DecidableEq V]

theorem mem_ker : s ∈ F.ker L v ψ ↔ ∀ δ t Z, MeasurableSet Z → (∀ g ∈ Z, t ≤ ψ (F.addr v δ g)) → L.along v (F.base v δ) t (L.only Z s) = 0 := by
  simp [ker, Cuts.along, Cuts.only_app _ (isOper_taylorAlong (.expo _) (F.exists_isGraph v _).choose_spec.isFn)]

theorem ker_anti (l : ∀ u, ψ u ≤ φ u ⊔ 0) : F.ker L v φ ≤ F.ker L v ψ := fun s h => mem_ker.2 fun δ t Z m k => by
  obtain p | p := le_or_gt t 0
  · simp [Cuts.along, exponent_eq_zero_of_nonpos p, show taylorAlong 0 v (F.base v δ) = fun _ => 0 by ext; simp [taylorAlong]]
  exact mem_ker.1 h δ t Z m fun g z => (le_max_iff.1 ((k g z).trans (l _))).resolve_right p.not_ge

theorem ker_inl (e : F.up v = .inl u) (ψ) : F.ker L v ψ = L.graphKer u v ψ := by unfold ker addr base; rw [e]; rfl

theorem ker_inr {x} (e : F.up v = .inr x) (m : Measurable ψ) : F.ker L v ψ = L.boxKer [v] (fun _ => place x.1 x.2) fun _ => ψ := by
  have p (z) : point z = place 1 z := by simp [place]
  have q (δ g) : onLeaf (shift x.1 1 δ) g = shift x.1 g δ := by simp [onLeaf, shift, mul_assoc]
  unfold ker addr base; ext s
  simp only [e, Cuts.mem_boxKer, Submodule.mem_iInf, LinearMap.mem_ker, List.mem_singleton, forall_eq, List.map_singleton, List.prod_singleton, Sum.elim_inr]
  refine ⟨fun h Z y t ⟨a, u, b, c⟩ => ?_, fun h δ t Z a b => ?_⟩
  · obtain ⟨δ, rfl, d⟩ := smul_place_eq_iff.1 (b.trans (p _))
    rw [← d]; exact h δ _ _ (measurable_pi_apply v a) fun g z => q .. ▸ c _ z
  have k := m.comp (measurable_onLeaf (shift x.1 1 δ)) (measurableSet_Ici (a := t))
  rw [← Set.inter_eq_left.2 (show Z ⊆ eval v ⁻¹' (ψ ∘ onLeaf (shift x.1 1 δ) ⁻¹' .Ici t) from fun g z => by simpa [q] using b g z),
    Cuts.only_inter a (measurable_pi_apply v k)]
  exact (congrArg (L.only Z) (h (fun _ => _) (fun _ => unitMat δ • x.2) (fun _ => t)
    ⟨k, _, (smul_place_eq_iff.2 ⟨δ, rfl, rfl⟩).trans (p _).symm, fun _ => id⟩)).trans (map_zero _)

theorem vanishes_of_mem (h : s ∈ F.ker L v ψ) {δ t} (m : MeasurableSet Z) (l : ∀ g ∈ Z, t ≤ ψ (F.addr v δ g)) :
    L.Vanishes (fun _ => F.dist v δ) t (L.only Z s) := by
  simpa [mem_ker.1 h δ t Z m l] using! Cuts.vanishes_sub_along (Cuts.only_univ_only m s) (F.exists_isGraph v δ).choose_spec.isFn v t

theorem Locally.of_mem (k) (a : ∀ v, Measurable (c k v)) (h : ∀ v, s ∈ F.ker L v (c k v)) : F.Locally L c s := fun _ δ β _ m _ l =>
  Cuts.only_mem_of_fibres m (fun g v => β v ≤ c k v (F.addr v (δ v) g)) (by have := F.measurable_addr; fun_prop) (Set.toFinite _) fun _ y m g o e =>
    let ⟨v, a, b⟩ := l g (y o) k; (vanishes_of_mem (h v) m fun g o => (congrFun (e g o) v).mpr b).mem a

theorem Locally.of_single {e : κ → V} {ψ : κ → Gt → ℝ} (h : ∀ (S : Finset V) (δ : V → Dˣ) (β : V → ℝ) Z, MeasurableSet Z → (∀ k, e k ∈ S ∧ 0 < β (e k)) →
    (∀ g ∈ Z, ∀ k, β (e k) ≤ ψ k (F.addr (e k) (δ (e k)) g)) → L.only Z s ∈ L.missing (fun v _ => F.dist v (δ v)) S β) :
    F.Locally L (fun k => Pi.single (e k) (ψ k)) s := by
  intro S δ β Z m p l
  have this (g) (z : g ∈ Z) (k) : e k ∈ S ∧ β (e k) ≤ ψ k (F.addr (e k) (δ (e k)) g) := by
    obtain ⟨v, a, b⟩ := l g z k
    obtain rfl : v = e k := by_contra fun n => (p v a).not_ge (by simpa [n] using b)
    exact ⟨a, by simpa using b⟩
  obtain rfl | ⟨g, z⟩ := Z.eq_empty_or_nonempty
  exacts [by simp, h S δ β Z m (fun k => ⟨(this g z k).1, p _ (this g z k).1⟩) fun g z k => (this g z k).2]

theorem Locally.of_taylor {l : List V} {ψ : V → Gt → ℝ} (h : ∀ (δ : V → Dˣ) (t : V → ℝ) Z, MeasurableSet Z →
    (∀ v ∈ l, ∀ g ∈ Z, t v ≤ ψ v (F.addr v (δ v) g)) → L.only Z ((l.map fun v => L.along v (F.base v (δ v)) (t v)).prod s) = 0) :
    F.Locally L (fun v : {v // v ∈ l} => Pi.single v.1 (ψ v)) s := .of_single fun S δ β Z m a b => by
  rw [← sub_zero (L.only Z s), ← h δ β Z m fun v o g z => b g z ⟨v, o⟩]
  replace a (v) (o : v ∈ l) : v ∈ S := (a ⟨v, o⟩).1
  clear h b
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 a
    obtain ⟨𝕜, k, -⟩ := F.exists_isGraph v (δ v)
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Cuts.along, Cuts.only_app _ (isOper_taylorAlong (.expo _) k), ← sub_add_sub_cancel]
    exact add_mem (ih b) (Cuts.Vanishes.mem a (Cuts.vanishes_sub_along (Cuts.only_univ_only m _) k v _))

end Forest

end SteinbergRankThree.Lam
