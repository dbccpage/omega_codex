import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs

noncomputable section
namespace SteinbergForms.Absolute
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub
open GaussianFoundations.Laurent (Op)

variable {I R : Type} [Ring R] {k K L : Lin} {N : I → Lin} [∀ i, Ranked (N i)] {l : Filter I}

theorem norm_sub_eq_zero [Ranked L] {x y : Op L} : ‖x - y‖ = 0 ↔ x = y := by
  rw [← Op.graph_inj, ← dist_eq_zero (x := x.graph), Op.dist_graph]; simp

@[simp] theorem norm_op_zero [Ranked L] : ‖(0 : Op L)‖ = 0 := by simp [← Op.rk_range]

theorem exists_limOp (𝒰 : Ultrafilter I) (N : I → Lin) [∀ i, Ranked (N i)] :
    ∃ (M : Lin) (_ : Ranked M) (f : (∀ i, Op (N i)) →+* Op M), ∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖f x‖) := by
  obtain ⟨M, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 N
  choose f e using fun x : ∀ i, Op (N i) => (Op.exists_graph (Γ := Λ.lim fun i => (x i).graph)).2
    ⟨by rw [← Λ.lim_map _ trivial]; simp, by rw [← Λ.lim_comap _ trivial]; simp⟩
  refine ⟨M, inferInstance, .mk' ⟨⟨f, ?_⟩, fun x y => ?_⟩ fun x y => ?_, fun x => ?_⟩
  · exact Op.graph_inj.1 (by simp [e, Op.graph_one, relOfMat])
  · exact Op.graph_inj.1 (by simp [e, Op.graph_mul, relComp, relSymm])
  · exact Op.graph_inj.1 (by simp [e, Op.graph_add, relComp, relOfMat, relProd, relSymm])
  have := Λ.tendsto_rk fun i => (x i).graph.map .snd
  rwa [Λ.lim_map _ trivial, ← e] at this

variable (l) in
def Near (x y : ∀ i, Op (N i)) : Prop := Tendsto (fun i => ‖x i - y i‖) l (𝓝 0)

theorem Near.of_eq {x y : ∀ i, Op (N i)} (h : ∀ᶠ i in l, x i = y i) : Near l x y := tendsto_nhds_of_eventually_eq (h.mono fun _ => norm_sub_eq_zero.2)

variable (l) in
structure NearHom (f : ∀ i, R → Op (N i)) : Prop where
  one : Near l (f · 1) fun _ => 1
  add (a b) : Near l (f · (a + b)) fun i => f i a + f i b
  mul (a b) : Near l (f · (a * b)) fun i => f i a * f i b

theorem NearHom.of_hom (f : ∀ i, R →+* Op (N i)) : NearHom l (f ·) :=
  ⟨.of_eq (by simp), fun _ _ => .of_eq (by simp), fun _ _ => .of_eq (by simp)⟩

variable [Sited k] [Sited K] {Q : Rep k} {j : SitedFieldEmbedding k K} {graph : R → K.Sub (Unit ⊕ Unit)} {rank : R → ℝ}

theorem Joint.of_near (l : Filter I) [l.NeBot] (old : ∀ i, Op Q.N → Op (N i)) (act : ∀ i, R → Op (N i)) (old_hom : NearHom l old)
    (act_hom : NearHom l act) (norm_baseMap : ∀ r, Tendsto (‖old · r‖) l (𝓝 ‖r‖)) (norm_act : ∀ a, Tendsto (‖act · a‖) l (𝓝 (rank a)))
    (act_const : ∀ a (b : Op k), graph a = j b.graph → Near l (act · a) (old · (Q.act b)))
    (commute : ∀ (S : Set Site) r a, S.Countable → Q.Within S r → On Sᶜ (graph a) → Near l (fun i => old i r * act i a) fun i => act i a * old i r) :
    Nonempty (Joint Q j graph rank) := by
  obtain ⟨M, _, f, t⟩ := exists_limOp (.of l) N
  have norm {x c} (h : Tendsto (‖x ·‖) l (𝓝 c)) : ‖f x‖ = c := tendsto_nhds_unique (t x) (h.mono_left (Ultrafilter.of_le l))
  have eq {x y} (h : Near l x y) : f x = f y := norm_sub_eq_zero.1 (map_sub f x y ▸ norm h)
  have hom {A : Type} [Ring A] {g : ∀ i, A → Op (N i)} (h : NearHom l g) : ∃ φ : A →+* Op M, ∀ a, φ a = f (g · a) :=
    ⟨.mk' ⟨⟨fun a => f (g · a), (eq h.one).trans (map_one f)⟩, fun a b => (eq (h.mul a b)).trans (map_mul f ..)⟩
      fun a b => (eq (h.add a b)).trans (map_add f ..), fun _ => rfl⟩
  obtain ⟨⟨o, ho⟩, φ, e⟩ := And.intro (hom old_hom) (hom act_hom)
  refine ⟨M, o, φ, fun r => ho r ▸ norm (norm_baseMap r), fun a => e a ▸ norm (norm_act a), fun h => ?_, fun c w h => ?_⟩
  · rw [ho, e]; exact eq (act_const _ _ h)
  · rw [Commute, SemiconjBy, ho, e, ← map_mul, ← map_mul]; exact eq (commute _ _ _ c w h)

theorem Joins.limit (l : Filter I) [l.NeBot] {F : I → Lin} [∀ i, Sited (F i)] {T : I → Type} [∀ i, Ring (T i)] {e : ∀ i, SitedFieldEmbedding k (F i)}
    {g : ∀ i, T i → (F i).Sub (Unit ⊕ Unit)} {ρ : ∀ i, T i → ℝ} (h : ∀ i, Joins (e i) (g i) (ρ i)) (A : Subring ((∀ i, T i) × R))
    (zero : rank 0 = 0) (lim : ∀ p ∈ A, Tendsto (fun i => ρ i (p.1 i)) l (𝓝 (rank p.2)))
    (const : ∀ a (b : Op k), graph a = j b.graph → ∃ x, (x, a) ∈ A ∧ ∀ i, g i (x i) = e i b.graph)
    (off : ∀ (S : Set Site) a, S.Countable → On Sᶜ (graph a) → ∃ x, (x, a) ∈ A ∧ ∀ i, On Sᶜ (g i (x i))) : Joins j graph rank := fun Q => by
  have J (i) := (h i Q).some
  choose x m _ using fun a => off ∅ a Set.countable_empty (by simp)
  have near {a y} (n : (y, a) ∈ A) : Near l (fun i => (J i).act (x a i)) fun i => (J i).act (y i) := by
    simpa [Near, ← map_sub, Joint.norm_act, zero] using lim _ (sub_mem (m a) n)
  refine Joint.of_near l (fun i => (J i).old) (fun i a => (J i).act (x a i)) (.of_hom _) ⟨by simpa using near (y := 1) (one_mem A),
    fun a b => by simpa using near (a := a + b) (y := x a + x b) (add_mem (m a) (m b)),
    fun a b => by simpa using near (a := a * b) (y := x a * x b) (mul_mem (m a) (m b))⟩ (by simp [Joint.norm_baseMap])
    (fun a => by simpa [Joint.norm_act] using lim _ (m a)) (fun a b c => ?_) fun S r a c w o => ?_
  · obtain ⟨y, n, q⟩ := const a b c
    simpa only [fun i => (J i).act_const (q i)] using near n
  obtain ⟨y, n, q⟩ := off S a c o
  refine squeeze_zero (fun _ => rk_nonneg _) (fun i => ?_) (by simpa using Tendsto.add (near n) (near n))
  have key {L : Lin} [Ranked L] {u v z : Op L} (c : Commute u z) : ‖u * v - v * u‖ ≤ ‖v - z‖ + ‖v - z‖ := by
    rw [show u * v - v * u = u * (v - z) + (v - z) * -u by rw [mul_sub, c.eq]; noncomm_ring]
    refine ((rk_mono Op.range_add_le).trans (rk_sup_le ..)).trans (add_le_add ?_ (rk_mono Op.range_mul_le))
    simpa only [Op.rk_ker, sub_le_sub_iff_left, Op.rk_range] using
      rk_mono (show (v - z).ker ≤ (u * (v - z)).ker from fun _ => by simp +contextual [-Op.sub_apply])
  exact key ((J i).commute c w (q i))

end SteinbergForms.Absolute
