import Gln.GaussianModel.RationalPoints.SquareVolumes.MixedVolumes

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Rules
variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow}
  {c : Curve L Z} (Λ : Flat c L') {F : Axis c} {Y : L'.Sub ι} {Y' : L'.Sub κ} {ψ : Z → ℝ} {w : ℝ} {S : Set Site}

def dom (y : c.Point) : Class L' := Λ.cls fun _ => y.Dom

theorem acts (y : c.Point) : Λ.Acts fun _ => y.emb := Λ.acts_of_neutral fun _ _ _ X _ => y.neutral X

def frozen (y : c.Point) : PartialRankEmbedding (dom Λ y) L' := (acts Λ y).emb

variable {Λ}

theorem to_frozen {X : ℕ → L.Sub ι} (t : Λ.To X Y) (a : ∀ n, c.Alg (X n)) :
    ∀ᶠ y in c.generic, dom Λ y Y ∧ Λ.To (fun n => y (X n)) (frozen Λ y Y) :=
  (eventually_countable_forall.2 fun n => c.eventually_dom (a n)).mono fun y d => ⟨⟨X, t, d⟩, (acts Λ y).to_emb t d⟩

theorem eventually_dom : Λ.K Y → ∀ᶠ y in c.generic, dom Λ y Y := fun ⟨_, t, a⟩ => (to_frozen t a).mono fun _ h => h.1

theorem const_frozen {y} : dom Λ y Y → Λ.C (frozen Λ y Y) := fun ⟨_, t, d⟩ => ⟨_, (acts Λ y).to_emb t d, fun _ => y.const _⟩

theorem frozen_const : Λ.C Y → ∀ᶠ y in c.generic, frozen Λ y Y = Y := fun ⟨_, t, a⟩ =>
  (to_frozen t fun n => c.alg_of_const (a n)).mono fun y h => (h.2.congr (.of_forall fun n => y.map_const (a n))).unique t

theorem on_frozen (m : Λ.K Y) (o : On S Y) : ∀ᶠ y in c.generic, On S (frozen Λ y Y) := by
  obtain ⟨T, l, n, e⟩ := o
  have key {U} (l : T ⊆ U) (i : (U \ T).Infinite) : ∀ᶠ y in c.generic, On U (frozen Λ y Y) :=
    let ⟨X, t, a⟩ := Λ.exists_alg_on m ⟨T, le_rfl, n, e⟩ l i
    (to_frozen t fun n => (a n).1).mono fun y h => Λ.on_of_to h.2 fun n => y.on (a n).2
  obtain ⟨A, a, i, d⟩ := Limit.exists_infinite n
  filter_upwards [key (U := T ∪ A) Set.subset_union_left (by simpa [d.sdiff_eq_left] using i),
    key d.subset_compl_left (Flat.infinite_compl_diff a n)] with y p q
  exact On.mono (On.inter p q) fun s h => l (h.1.resolve_right h.2)

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Module k L'.M] [Scalars k L'] [Λ.emb.KeepsScalars k]

variable (Λ) in
theorem frozen_keeps (a : k) : ∀ᶠ y in c.generic, (frozen Λ y).Keeps a := (eventually_dom (Λ.K.scalar a)).and (frozen_const (Λ.C.scalar a))

theorem rk_mix_le (f : Matrix (ι × κ) μ k) (h : Λ.Off F Y) (h' : Λ.Off F Y') (p : Profile ψ) (l : w ≤ F.width) : ∀ᶠ y in c.generic,
    F.width * rk (mix f (Λ.Γ F Y) Y' ⊓ (Λ.emb (F.K ψ ⊓ F.T w)).pow μ) ≤ h0 ⊥ (mix f Y (frozen Λ y Y')) (w - mass ψ) := by
  have g := Λ.const_Γ F Y
  filter_upwards [eventually_dom (Λ.C_le_K g), frozen_const g, eventually_dom h'.1, on_frozen h'.1 h'.2.2,
    to_frozen (Λ.to_emb (F.K ψ ⊓ F.T w)) fun _ => by in_class, F.eventually_value, c.eventually_dom (c.alg_of_const (F.const_T w)),
    F.ideal_top.inf_value, eventually_all.2 fun a => eventually_all.2 fun i => frozen_keeps Λ (f a i)] with y d e d' o ⟨u, t⟩ v dT j s
  have n := const_frozen d'
  have m : dom Λ y ((Λ.Γ F Y).left κ ⊔ Y'.right ι) := by in_class
  have m' : dom Λ y (mix f (Λ.Γ F Y) Y') := Class.kcomap_of_entries _ (fun a i => (s a i).1) m
  have le : frozen Λ y (mix f (Λ.Γ F Y) Y') ≤ Λ.Γ F (mix f Y (frozen Λ y Y')) := by
    rw [mix, PHom.map_kcomap_of_entries _ s m, mix, Λ.Sections_scalarComap]
    refine scalarComap_mono f (le_trans ?_ (Lax.sup_le ..))
    simp (disch := in_class) only [PHom.map_sup, PHom.map_left, PHom.map_right, e, Lax.map_left, Lax.map_right, Λ.Γ_const F n o, le_rfl]
  obtain ⟨X, q, a, x⟩ := Λ.exists_optimal_Γ F (mix_mem (f := f) _ h (off_of_const n o))
  rw [← (frozen Λ y).rk_eq (Class.inf _ m' (Class.pow _ u)), PHom.map_inf _ m' (Class.pow _ u), PHom.map_pow _ u]
  have := F.width_pos
  grw [le]
  refine (tendsto_nhds_unique ((x.inf (t.pow μ)).tendsto_rk.const_mul _) ((q.tendsto_h0 _).congr fun n => ?_)).le
  simpa [y.emb.map_inf (v ψ p).1 dT, (v ψ p).2, y.map_const (F.const_T w)] using ((j ψ p).rk_eq (a n) .zero l).symm

end GaussianFoundations.Points.Square
