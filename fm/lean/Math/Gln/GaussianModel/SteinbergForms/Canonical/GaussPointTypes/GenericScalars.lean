import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.CanonicalTests

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open Maass.Adic (Scalars)

variable {I ι κ J : Type} [Finite ι] [Finite κ] {E : Lin} [Tensor E] {K : I → Lin} [∀ p, Tensor (K p)] (e : ∀ p, SitedFieldEmbedding E (K p)) (Z : Set (∀ p, Scalars (K p)))

inductive Made : ∀ {ι : Type} [Finite ι], (∀ p, (K p).Sub ι) → Prop
  | const {ι : Type} [Finite ι] (X : E.Sub ι) : Made (e · X)
  | gen {z : ∀ p, Scalars (K p)} : z ∈ Z → Made fun p => (z p).val.graph
  | inf {ι : Type} [Finite ι] {X Y : ∀ p, (K p).Sub ι} : Made X → Made Y → Made fun p => X p ⊓ Y p
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : Made X → Made fun p => (X p).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : Made X → Made fun p => (X p).comap f

theorem perm_scalar (z : Scalars E) (g) : perm g z.val.graph = z.val.graph := On.fixed z.on_val (by simp)

theorem closed_made : Closed (Made e Z) := by
  refine ⟨fun {ι} _ => by simpa using Made.const (e := e) (Z := Z) (ι := ι) ⊤, .inf, .map, .comap, fun g _ h => ?_⟩
  induction h with
  | const X => simpa using Made.const (e := e) (Z := Z) (perm g X)
  | gen m => simpa only [perm_scalar] using .gen m
  | inf _ _ a b => simpa using a.inf b
  | map f _ a => simpa using a.map f
  | comap f _ a => simpa using a.comap f

variable {e Z} {X : ∀ p, (K p).Sub ι}

theorem Made.exists_pack (h : Made e Z X) : ∃ (n : ℕ) (g : Fin n → Z) (R : _), ∀ p, X p = pack (e p R) (.pi fun a => ((g a).1 p).val.graph) := by
  obtain ⟨f, k⟩ : ∃ f : Expr (⊤ : Class E) (fun _ : Z => Unit ⊕ Unit) ι, ∀ p, X p = f.eval ((e p).toHom.toPHom _) fun z => (z.1 p).val.graph := by
    induction h with
    | const X => exact (Expr.exists_const _ (X := X) trivial).imp fun _ h _ => by rw [h]; rfl
    | gen m => exact (Expr.exists_gen ⊤ (fun _ : Z => Unit ⊕ Unit) ⟨_, m⟩).imp fun _ h _ => by rw [h]
    | inf _ _ a b => obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b; exact (f.exists_inf g).imp fun _ h _ => by rw [h, ← a, ← b]
    | map m _ a => obtain ⟨f, a⟩ := a; exact (f.exists_map m).imp fun _ h _ => by rw [h, ← a]
    | comap m _ a => obtain ⟨f, a⟩ := a; exact (f.exists_comap m).imp fun _ h _ => by rw [h, ← a]
  obtain ⟨n, ⟨u⟩⟩ := Finite.exists_equiv_fin f.α
  refine ⟨n, (f.g <| u.symm ·), f.K.comap (.pull (Sum.map (fun a => (u a.1, a.2)) id)), fun p => ?_⟩
  ext y
  rw [k, Expr.eval, mem_pack, Lin.Sub.mem_relImage, (((Equiv.sigmaEquivProd f.α _).trans (u.prodCongr (.refl _))).injective.surjective_comp_right).exists]
  simp [Lin.Sub.Rel, Hom.toPHom, Sum.elim_map, Function.comp_def, u.surjective.forall]

theorem Made.eventually {l : Filter J} {W : J → _} (h : Made e Z X) (k : ∀ z ∈ Z, ∀ᶠ j in l, z ∈ W j) : ∀ᶠ j in l, Made e (W j) X := by
  induction h with
  | const X => exact .of_forall fun _ => .const X
  | gen m => exact (k _ m).mono fun _ => .gen
  | inf _ _ a b => exact (a.and b).mono fun _ h => h.1.inf h.2
  | map f _ a => exact a.mono fun _ => .map f
  | comap f _ a => exact a.mono fun _ => .comap f

variable (E) in
structure Condition where
  (n k l : ℕ)
  label : Fin n → Option ℝ
  R : E.Sub (Fin n × (Unit ⊕ Unit) ⊕ Fin k)
  f : Mat (Fin k) (Fin l)
  θ : ℝ

variable (E) in
def Big := Set (Condition E × ℕ)

variable (J) in
def Spread (L : Lin) [Tensor L] [ValuedField L] : Prop := ∃ u : J → Scalars L, (∀ r, Order (u r) 0) ∧ Pairwise fun a b => Order (u a - u b) 0

variable [∀ p, ValuedField (K p)] [Countable I]

theorem exists_agree (agree : Agree (Made e Z)) (pure : Pure (Made e Z)) {y : ℝ → _} (small : Z ⊆ .range y) {z : Big E → ∀ p, Scalars (K p)} {s} (s0 : 0 ≤ s)
    (ord : ∀ p r, Order (z r p) s) (far : ∀ p, Pairwise fun a b => Order (z a p - z b p) s) : ∃ r, Agree (Made e (insert (z r) Z)) := by
  let t (c : Condition E) (r p) := test c.θ c.f (pack (e p c.R) (.pi fun a => ((c.label a).elim (z r) y p).val.graph))
  let bad (c : Condition E) := {r | 0 < c.θ ∧ (∀ a, ∀ s ∈ c.label a, y s ∈ Z) ∧ ¬∀ p q, t c r p = t c r q}
  have few (c) : (bad c).Countable := by
    obtain z | ⟨_, θ0, mem, -⟩ := (bad c).eq_empty_or_nonempty
    · simp [z]
    have cl := closed_made e Z
    have made := ((Made.const c.R).inf ((cl.pi (X := fun a p => (c.label a).elim ⊤ fun s => (y s p).val.graph) fun a => by
      obtain h | ⟨s, h⟩ := (c.label a).eq_none_or_eq_some <;> rw [h]
      exacts [cl.top, .gen (mem a s h)]).comap .fst)).map (.pull (Sum.map (Prod.map (Subtype.val (p := (c.label · = none))) id) id))
    refine Set.Countable.mono ?_ (mem_cocountable.1 (test_graph cl pure agree s0 ord far made c.f θ0))
    refine fun r h k => h.2.2 fun p q => ?_
    have eq {L : Lin} (R : L.Sub (Fin c.n × (Unit ⊕ Unit) ⊕ Fin c.k)) (G : _ → L.Sub (Unit ⊕ Unit)) : pack R (.pi fun a => G ((c.label a).elim (z r) y)) =
        pack ((R ⊓ (Lin.Sub.pi fun a => (c.label a).elim ⊤ (G <| y ·)).comap .fst).map (.pull (Sum.map (Prod.map (Subtype.val (p := (c.label · = none))) id) id)))
          (.pi fun _ => G (z r)) := by
      rw [pack, pack, ← Lin.Sub.map_inf_comap, Lin.Sub.map_map, inf_assoc]
      congr 1
      · ext; simp
      congr 1; ext x
      simp [← forall_and]
      exact forall_congr' fun a => by cases c.label a <;> simp
    exact (congrArg _ (eq _ fun z => (z p).val.graph)).trans ((k p q).trans (congrArg _ (eq _ fun z => (z q).val.graph)).symm)
  obtain ⟨r, good⟩ : ∃ r, ∀ c, r ∉ bad c := by
    by_contra! h
    choose c m using h
    choose n inj using fun c => Set.countable_iff_exists_injOn.1 (few c)
    refine Function.cantor_injective (fun r : Big E => (c r, n (c r) r)) fun a b h => ?_
    obtain ⟨u, v⟩ := Prod.mk.inj h
    exact inj (c a) (m a) (u ▸ m b) (by rw [v, u])
  refine ⟨r, fun ι κ _ _ f X m θ θ0 => ?_⟩
  obtain ⟨⟨k, ⟨u⟩⟩, l, ⟨v⟩⟩ := And.intro (Finite.exists_equiv_fin ι) (Finite.exists_equiv_fin κ)
  obtain ⟨n, g, R, eq⟩ := (m.map (.pull u.symm)).exists_pack
  have ex (a) : ∃ o : Option ℝ, (∀ s ∈ o, y s ∈ Z) ∧ o.elim (z r) y = g a :=
    (g a).2.elim (fun h => ⟨none, by simp, h.symm⟩) fun h => let ⟨s, e⟩ := small h; ⟨s, by simpa [e], e⟩
  choose o mem label using ex
  have same {L : Lin} [Tensor L] [ValuedField L] (X : L.Sub ι) : test θ ((Mat.pull v.symm).comp (f.comp (.pull u))) (X.map (.pull u.symm)) = test θ f X := by
    have inv {α : Type} [Finite α] {n} (u : α ≃ Fin n) : (Mat.pull u).comp (.pull u.symm) = 1 := by ext; simp
    rw [test, test, lat, Hom.map_map, ← Lin.Sub.map_inf_comap, comap_ball_of_section (.pull u) (by simp [Function.comp_def]), ← Lin.Sub.map_map, ← Lin.Sub.map_map, Lin.Sub.map_map _ (.pull u), inv,
      len_map _ _ _, comap_ball_of_section (.pull v) (by simp [Function.comp_def])]
    congr 3; ext; simp [lat]
  simpa only [t, label, ← eq, same] using not_not.1 fun h => good ⟨n, k, l, o, R, (Mat.pull v.symm).comp (f.comp (.pull u)), θ⟩ ⟨θ0, mem, h⟩

theorem exists_scalars (agree : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X, ∀ θ > 0, ∀ p q, test θ f (e p X) = test θ f (e q X))
    (pure : ∀ Z, Agree (Made e Z) → Pure (Made e Z)) (spread : ∀ p, Spread (Big E) (K p)) :
    ∃ Z, Agree (Made e Z) ∧ ∀ s : ℝ, ∃ z ∈ Z, ∀ p, Order (z p) |s| := by
  choose u unit far using spread
  let z (x : ℝ × Big E) (p) := Prevaluation.OfValued.power |x.1| * u p x.2
  have ord (s p r) : Order (z (s, r) p) |s| := by simpa using (Order.power |s|).mul (unit p r)
  obtain ⟨G, -, ⟨inj, h⟩, max⟩ := zorn_subset_nonempty {G | G.InjOn Prod.fst ∧ Agree (Made e (z '' G))} (fun c m chain ne => by
      have := ne.to_subtype
      have := chain.directedOn.isDirectedOrder
      refine ⟨⋃₀ c, ⟨fun _ ⟨a, i, x⟩ _ ⟨b, j, y⟩ => let ⟨_, k, u, v⟩ := chain.directedOn a i b j; (m k).1 (u x) (v y), fun _ _ _ _ f _ h => ?_⟩,
        fun _ => Set.subset_sUnion_of_mem⟩
      obtain ⟨G, h⟩ := (h.eventually (l := atTop) (W := fun G : c => z '' G) fun _ ⟨x, ⟨G, i, m⟩, e⟩ =>
        (eventually_ge_atTop ⟨G, i⟩).mono fun _ l => ⟨x, l m, e⟩).exists
      exact (m G.2).2 f h) ∅ ⟨by simp, fun _ _ _ _ f X h => by
      obtain ⟨Y, k⟩ : ∃ Y, ∀ p, X p = e p Y := by
        obtain ⟨n, g, R, k⟩ := h.exists_pack
        exact ⟨pack R (.pi fun _ => ⊥), fun p => by rw [k, Hom.map_pack, Lax.map_pi]; congr! 3 with a; simpa using (g a).2⟩
      simpa only [k] using agree f Y⟩
  refine ⟨_, h, fun s => ?_⟩
  suffices s ∈ Prod.fst '' G by obtain ⟨x, m, rfl⟩ := this; exact ⟨_, ⟨x, m, rfl⟩, (ord _ · _)⟩
  by_contra new
  have : Nonempty (Big E) := ⟨(∅ : Set _)⟩
  obtain ⟨r, k⟩ := exists_agree h (pure _ h) (y := z ∘ Function.invFunOn Prod.fst G) (Set.image_subset_iff.2 fun x m => ⟨x.1, congrArg z (inj.leftInvOn_invFunOn m)⟩)
    (abs_nonneg s) (ord s) fun p _ _ n => by simpa [z, mul_sub] using (Order.power |s|).mul (far p n)
  exact new ⟨(s, r), max ⟨(Set.injOn_insert fun m => new ⟨_, m, rfl⟩).2 ⟨inj, new⟩, by rwa [Set.image_insert_eq]⟩ (Set.subset_insert (s, r) G) (.inl rfl), rfl⟩

end SteinbergForms.Canonical.Types
