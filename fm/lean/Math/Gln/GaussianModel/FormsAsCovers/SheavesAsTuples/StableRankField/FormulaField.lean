import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.RankMultiplicativity
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.ApproximateIsomorphisms
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.PigeonholeConstants

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open RamanujanBound.DeFinettiTheory (Symmetric map_injective)

section
variable {N N' : Lin} [Ranked N] [Ranked N'] {A : Type} [Ring A]

variable (A) in
def Roomy : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {κ : Type} [Finite κ] (x : κ → A),
  ∃ E : MatrixUnits ι A, ∀ i j k, Commute (E.e i j) (x k)

theorem exists_units (R : Type) [OpField R] (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Set Site} (c : S.Countable) :
    ∃ E : MatrixUnits ι R, ∀ i j, Lies Sᶜ (E.e i j) := by
  obtain ⟨E, m, s, -⟩ := exists_matrix_units R ι
  obtain ⟨g, -, l⟩ := (Lies.of_fixed (x := (1 : R)) smul_one).exists_copy c (Nominal.lies E)
  exact ⟨.map ⟨E, m, s⟩ (MulSemiringAction.toRingHom _ _ g), fun i j => (l.apply i).apply j⟩

omit [Ranked N] [Ranked N'] in
theorem isPacking_map {ι : Type} [Finite ι] {Φ : N.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (φ : Hom N N') : IsPacking (φ Φ) :=
  ⟨h.source.elim fun Q e => ⟨φ Q, by rw [← φ.map_map, e, Lax.map_pow]⟩, by rw [← φ.map_map, h.target, φ.map_top],
    by simpa using congrArg (φ ·) h.functional, by simpa using congrArg (φ ·) h.injective⟩

theorem roomy_opField (R : Type) [OpField R] : Roomy R := fun ι _ _ _ _ _ x =>
  let ⟨_, c, l⟩ := exists_lies x
  (exists_units R ι c).imp fun _ h i j k => ((h i j).apart (l.apply k) disjoint_compl_left).commute

theorem Roomy.exists_emb (h : Roomy A) (a : A →+* Op N) (b : A →+* Op N') (r : ∀ x, ‖b x‖ = ‖a x‖)
    (gen : ∀ P : Class N, (∀ x, P (a x).graph) → ∀ {ι : Type} [Finite ι] (X : N.Sub ι), P X) : ∃ φ : Emb N N', ∀ x, (b x).graph = φ (a x).graph := by
  classical
  obtain ⟨m, e⟩ := exists_matching a b fun {ι κ} _ _ M => by
    obtain ⟨E, c⟩ := h (Option (κ ⊕ ι)) (uncurry M)
    have p := (E.map a).rk_null (M := fun k i => a (M k i)) fun _ _ k i => (c _ _ (k, i)).map a
    have q := (E.map b).rk_null (M := fun k i => b (M k i)) fun _ _ k i => (c _ _ (k, i)).map b
    have := r (Op.flat E.e M)
    simp only [Op.map_flat] at this; simp only [MatrixUnits.map, this] at p q; linarith
  have all : ∀ (ι : Type) [Finite ι] (X : N.Sub ι), ∃ Y, m.Rel X Y := fun _ _ => gen m.dom fun x => ⟨_, e x⟩
  choose F f using all
  exact ⟨⟨.mk' (F _) (fun _ _ => m.unique (f ..) (m.inf (f ..) (f ..))) (fun _ _ => m.unique (f ..) (m.map _ (f ..)))
    fun _ _ => m.unique (f ..) (m.comap _ (f ..)), fun _ => m.rk_eq (f ..)⟩, fun x => m.unique (e x) (f ..)⟩

end

structure Register (R B : Type) [OpField R] [Ring B] [MulSemiringAction Laurent.Sym B] where
  ops : Set Site → Subring B
  mono : Monotone ops
  exists_ops (b) : ∃ S : Set Site, S.Countable ∧ b ∈ ops S
  copy {S b} (g : Laurent.Sym) : b ∈ ops S → g • b ∈ ops (g '' S)
  fixed {S b} {g : Laurent.Sym} : b ∈ ops S → (∀ s ∈ S, g s = s) → g • b = b
  const : R →+* B
  const_smul (g : Laurent.Sym) (x) : const (g • x) = g • const x
  const_comm {S b x} : b ∈ ops S → Lies Sᶜ x → Commute (const x) b
  inner (g : Laurent.Sym) {T : Set Site} (F : Finset B) : T.Countable → (∀ s ∈ T, g s = s) →
    ∃ θ, IsUnit θ ∧ (∃ S ⊆ Tᶜ, S.Countable ∧ θ ∈ ops S) ∧ ∀ b ∈ F, θ * b = g • b * θ
  r : B → ℝ
  r_const (x) : r (const x) = ‖x‖
  r_mul {S T x y} : Disjoint S T → x ∈ ops S → y ∈ ops T → r (x * y - y * x) = 0 ∧ r (x * y) = r x * r y
  r_line {S T x y} (E : MatrixUnits Bool R) : Disjoint S T → x ∈ ops S → y ∈ ops T → (∀ i j, Lies (S ∪ T)ᶜ (E.e i j)) →
    ∀ b, r (const (E.e false false) * x + const (E.e b !b) * y) = (r x + r y - r x * r y) / 2

namespace Register
variable {R B : Type} [OpField R] [Ring B] [MulSemiringAction Laurent.Sym B] (Z : Register R B) {S T : Set Site}

include Z in
theorem roomy : Roomy B := fun ι _ _ _ _ _ x => by
  choose S c m using fun k => Z.exists_ops (x k)
  obtain ⟨E, l⟩ := exists_units R ι (Set.countable_iUnion c)
  exact ⟨E.map Z.const, fun i j k => Z.const_comm (Z.mono (Set.subset_iUnion ..) (m k)) (l i j)⟩

variable {N : Lin} [Ranked N] (ρ : B →+* Op N) (e : ∀ b, ‖ρ b‖ = Z.r b)
include e

theorem free {x y} (c : S.Countable) (c' : T.Countable) (d : Disjoint S T) (m : x ∈ Z.ops S) (n : y ∈ Z.ops T) : Free (ρ x) (ρ y) := by
  obtain ⟨E, l⟩ := exists_units R Bool (c.union c')
  have p i j := (Z.const_comm (Z.mono Set.subset_union_left m) (l i j)).map ρ
  have q i j := (Z.const_comm (Z.mono Set.subset_union_right n) (l i j)).map ρ
  have row := (E.map (ρ.comp Z.const)).norm_row p q
  have col := (E.map (ρ.comp Z.const)).norm_col p q
  have a := Z.r_line E d m n l; have b := Z.r_mul d m n
  simp [← e] at a b row col
  refine ⟨sub_eq_zero.1 (Op.ext fun v => congrFun ((rk_eq_zero.1 b.1).le (x := fun _ => _) (Op.mem_range.2 ⟨v, rfl⟩)) ()), b.2, by linarith, ?_⟩
  linarith [rk_sup_add_inf (ρ x).range (ρ y).range, (ρ x).rk_range, (ρ y).rk_range]

def symmetric : Symmetric N where
  gen S := {r | ∃ b ∈ Z.ops S, r = fun g : Laurent.Sym => ρ (g • b)}
  test _ := {fun _ => ⊤}
  gen_mono _ _ l _ := .imp fun _ h => ⟨Z.mono l h.1, h.2⟩
  test_mono := monotone_const
  gen_copy g := by rintro _ ⟨b, m, rfl⟩; exact ⟨_, Z.copy g m, by simp [mul_smul]⟩
  test_copy := by simp
  gen_fixed f := by rintro _ ⟨b, m, rfl⟩; simp [Z.fixed m f]
  test_fixed := by simp
  top _ := rfl
  commute d := by
    rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩
    have := (Z.r_mul d m n).1; simp only [← e, map_sub, map_mul, one_smul] at this ⊢
    exact sub_eq_zero.1 (Op.ext fun v => congrFun ((rk_eq_zero.1 this).le (x := fun _ => _) (Op.mem_range.2 ⟨v, rfl⟩)) ())
  stable _ _ _ := by rintro _ rfl; exact Class.top _
  apart _ := by rintro _ rfl _ rfl; simp
  inner g T cT f := by
    classical
    choose θ u s c using fun F => Z.inner g F cT f
    refine ⟨atTop.map fun F g => ρ (g • θ F), frequently_map.2 (.of_forall fun F => ⟨by simpa using (u F).map ρ,
      (s F).imp fun _ h => ⟨h.1, h.2.1, _, h.2.2, rfl⟩⟩), fun S _ => ⟨?_, ?_⟩⟩
    · rintro _ ⟨b, -, rfl⟩
      exact eventually_map.2 ((eventually_ge_atTop {b}).mono fun F h => by simpa using congrArg ρ (c F b (by simpa using h)))
    · rintro _ rfl; exact eventually_map.2 (.of_forall fun F => by simp [Op.turn_eq_iff ((u F).map ρ)])

theorem exists_field : ∃ (F : Lin) (_ : Tensor F) (β : B →+* Op F), (∀ (g : Laurent.Sym) b, β (g • b) = g • β b) ∧ (∀ b, ‖β b‖ = Z.r b) ∧
    (⊤ : Galois.SubField F).Swaps ⊤ ∧ ∀ P : Class F, (∀ x, P (β x).graph) → ∀ {ι : Type} [Finite ι] (X : F.Sub ι), P X := by
  obtain ⟨F, _, i, onto⟩ := (Z.symmetric ρ e).isOrbits.exists_sited
  replace onto : (Z.symmetric ρ e).Onto i := fun _ _ X => onto X
  have this (b : B) : ∃ x : Op F, ∀ g : Laurent.Sym, Op.mapHom i.toHom (g • x) = ρ (g • b) :=
    let ⟨_, c, m⟩ := Z.exists_ops b; (onto.gen c ⟨b, m, rfl⟩).elim fun x h => ⟨x, h⟩
  choose f copy using this
  have q (b) : Op.mapHom i.toHom (f b) = ρ b := by simpa only [one_smul] using copy b 1
  have inj : Injective (Op.mapHom i.toHom) := map_injective i
  obtain ⟨β, rfl⟩ : ∃ β : B →+* Op F, β = f := ⟨.mk' ⟨⟨f, inj (by simp only [q, _root_.map_one])⟩, fun _ _ => inj (by simp only [q, map_mul])⟩
    fun _ _ => inj (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, q, map_add]), rfl⟩
  have smul (g : Laurent.Sym) (b) : β (g • b) = g • β b := inj (by rw [copy, q])
  have gen (P : Class F) (h : ∀ x, P (β x).graph) {ι : Type} [Finite ι] (X : F.Sub ι) : P X := by
    have {ι : Type} [Finite ι] {Y : _ → N.Sub ι} (o : (Z.symmetric ρ e).Orbit Y) : ∃ X, P X ∧ i X = Y 1 := by
      induction o with
      | gen _ m => obtain ⟨b, -, rfl⟩ := m; exact ⟨_, h b, by simp [← q]⟩
      | test _ m => exact ⟨⊤, P.top, by cases m; simp⟩
      | top => exact ⟨⊤, P.top, by simp⟩
      | inf _ _ a b => obtain ⟨_, a, e⟩ := a; obtain ⟨_, b, f⟩ := b; exact ⟨_, P.inf a b, by simp [e, f]⟩
      | map _ a => obtain ⟨_, a, e⟩ := a; exact ⟨_, P.map a, by rw [Hom.map_map, e]⟩
      | comap _ a => obtain ⟨_, a, e⟩ := a; exact ⟨_, P.comap a, by rw [Hom.map_comap, e]⟩
    simpa using this ((onto _).2 ⟨X, fun _ => rfl⟩)
  have avoid {b} {T : Set Site} (c : T.Countable) (l : Lies Tᶜ (β b)) : ∃ S ⊆ Tᶜ, S.Countable ∧ ∃ b' ∈ Z.ops S, β b' = β b := by
    obtain ⟨U, sub, cU, fix⟩ := l
    obtain ⟨S, cS, m⟩ := Z.exists_ops b
    obtain ⟨g, f, d⟩ := exists_copy cU (cS.mono Set.sdiff_subset) c (T := S \ U) Set.disjoint_sdiff_right
    refine ⟨_, ?_, cS.image g, _, Z.copy g m, by rw [smul, fix g f]⟩
    rintro _ ⟨s, m, rfl⟩ t
    by_cases u : s ∈ U; exacts [sub u (f s u ▸ t), Set.disjoint_left.1 d t ⟨s, ⟨m, u⟩, rfl⟩]
  have G : Generates β.range := by
    refine ⟨fun g _ ⟨b, h⟩ => ⟨g • b, h ▸ smul g b⟩, gen _ fun b => formula_graph β.range.subtype ⟨_, b, rfl⟩, fun ι _ _ _ => ?_, ?_⟩
    · exact (Z.roomy ι Empty.elim).elim fun E _ => ⟨E.map β, fun _ _ => ⟨_, rfl⟩⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ a
      obtain ⟨T, c, l, l'⟩ := a.exists_countable
      obtain ⟨S, s, c, x', m, hx⟩ := avoid c l
      obtain ⟨S', s', c', y', n, hy⟩ := avoid c (l'.mono (Set.subset_compl_comm.1 s))
      exact .of_map i (by rw [← hx, ← hy, q, q]; exact Z.free ρ e c c' (disjoint_compl_right.mono_right s') m n)
  exact ⟨F, ⟨G.rk_tens⟩, β, smul, fun b => by simp [← e, ← q, ← Op.rk_range], fun g T c f _ _ X _ ε pos =>
    let ⟨θ, u, o, t⟩ := onto.inner g T c f X; ⟨_, trivial, o, Op.isPacking_graph.2 u, by simpa [t]⟩, gen⟩

end Register

theorem exists_near (k : Lin) [Tensor k] [Complete k] [Products k] [RamanujanBound.IsHard k] (ι : Type) [Fintype ι] {η : ℝ} (pos : 0 < η) : ∃ n : ℕ,
    ∀ {B : Type} [Ring B] [MulSemiringAction Laurent.Sym B] (Z : Register (Op k) B) {S : Set Site}, S.Countable →
    ∀ u : ι → Fin n → B, (∀ x a, u x a ∈ Z.ops S) → ∀ {I : Type} (l : Filter I) [l.NeBot] {N : I → Lin} [∀ i, Ranked (N i)] (ρ : ∀ i, B →+* Op (N i)),
    (∀ b, Tendsto (‖ρ · b‖) l (𝓝 (Z.r b))) →
      ∃ (side : Fin n → Bool) (e : Bool → Fin n → Op k), (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b a, side a ≠ b → e b a = 0) ∧
        ∀ᶠ i in l, Near η (fun x => ρ i (∑ a, Z.const (e true a) * u x a)) fun x => ρ i (∑ a, Z.const (e false a) * u x a) := by
  obtain ⟨c, hard⟩ := RamanujanBound.IsHard.out (L := k)
  refine (exists_constant_relation c ι (half_pos pos)).imp fun n rel B _ _ Z S cS u m I l _ N _ ρ t => ?_
  have limit (𝒰 : Ultrafilter I) (h : ↑𝒰 ≤ l) :
      ∃ ψ : B →+* Op (Ultraproduct 𝒰 N), (∀ b, (ψ b).graph = (ultra 𝒰 N).lim fun i => (ρ i b).graph) ∧ ∀ b, ‖ψ b‖ = Z.r b :=
    (RamanujanBound.exists_action_lim (ultra 𝒰 N) ρ fun _ => trivial).imp fun ψ e => ⟨e, fun b => by
      rw [← Op.rk_range, show (ψ b).range = (ultra 𝒰 N).lim fun i => (ρ i b).range by simp [Op.range, e]]
      exact tendsto_nhds_unique ((ultra 𝒰 N).tendsto_rk _) ((t b).mono_left h)⟩
  obtain ⟨ψ, -, r⟩ := limit _ (Ultrafilter.of_le l)
  obtain ⟨F, _, β, smul, norm, swaps, gen⟩ := Z.exists_field ψ r
  obtain ⟨i, -⟩ := (roomy_opField (Op k)).exists_emb (.id _) (β.comp Z.const) (by simp [norm, Z.r_const]) fun P h => mem_of_graphs h
  obtain ⟨K, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => F
  have := Ultra.complete Λ
  have := products_ultra Λ fun _ => ⟨fun ι _ _ => ((Products.out (L := k)).packings ι).elim fun Φ h => ⟨i Φ, isPacking_map h.1 i.toHom, trivial⟩, swaps⟩
  have : Maass.IsRich K := ⟨Products.out.rich⟩
  let γ := (Op.mapHom Λ.diag.toHom).comp β
  have graph (b) : (γ b).graph = Λ.lim fun _ => (β b).graph := by simp [γ, Ultra.diag_apply]
  have γs (g : Laurent.Sym) (b) : γ (g • b) = g • γ b := Op.graph_inj.1 (by simp [graph, smul])
  obtain ⟨side, e, orth, -, zero, iso⟩ := rel (hard.map (Λ.diag.comp i)) (γ.comp Z.const) (by simp [Z.const_smul, γs])
    (fun x => by rw [← Z.r_const, ← norm]; simp [γ, ← Op.rk_range]) cS (fun x a => γ (u x a)) fun x a =>
      (lies_iff cS).2 fun g f => by rw [← γs, Z.fixed (m x a) f]
  simp only [RingHom.comp_apply, ← map_mul, ← map_sum] at iso
  obtain ⟨-, near⟩ := ((near_of_nearIso iso (half_lt_self pos)).eventually Λ (fun _ => graph _) fun _ => graph _).exists
  refine ⟨side, e, orth, zero, mem_iff_ultrafilter.2 fun 𝒰 h => ?_⟩
  obtain ⟨ψ, graph, r⟩ := limit 𝒰 h
  obtain ⟨φ, q⟩ := Z.roomy.exists_emb β ψ (by simp [r, norm]) gen
  exact (near.map φ (fun _ => q _) fun _ => q _).eventually (ultra 𝒰 N) (fun _ => graph _) fun _ => graph _

end FormsAsCovers.Tuples.Stab
