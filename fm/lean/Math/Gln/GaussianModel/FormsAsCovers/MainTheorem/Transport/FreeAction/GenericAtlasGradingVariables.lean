import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GradingVariables
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ThinSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent Grand FormsAsCovers.Graph FormsAsCovers.Powers Filter Topology
open Grand.Variety (late ev od emb Consts)
open FormsAsCovers.Cover.Model (Independent isFree_iff)

theorem independent_prod {F G G' E E' : Type} [OpField F] [OpField G] [OpField G'] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {i : F →ₒ G}
    {j : G →ₒ G'} {x : AddChar E G} {t : AddChar E' G'} (a : Independent i x) (b : Independent j t) (c : ∀ k s, Commute (x k) s) (c' : ∀ k s, Commute (t k) s) :
    Independent (j.comp i) fun p : E' × E => t p.1 * j (x p.2) := fun ι _ e inj => by
  let _ : Consts F G := ⟨i⟩
  let _ : Consts G G' := ⟨j⟩
  let _ : Consts F G' := ⟨j.comp i⟩
  obtain ⟨V, _, m⟩ : ∃ V : Submodule ℚ E, Module.Finite ℚ V ∧ ∀ k, (e k).2 ∈ V :=
    ⟨_, .span_of_finite _ (Set.finite_range (e · |>.2)), fun k => Submodule.subset_span ⟨k, rfl⟩⟩
  obtain ⟨V', _, m'⟩ : ∃ V : Submodule ℚ E', Module.Finite ℚ V ∧ ∀ k, (e k).1 ∈ V :=
    ⟨_, .span_of_finite _ (Set.finite_range (e · |>.1)), fun k => Submodule.subset_span ⟨k, rfl⟩⟩
  obtain ⟨⟨v, p⟩, w, q⟩ := And.intro (exists_order V) (exists_order V')
  replace a : IsFree F (x.compAddMonoidHom V.subtype.toAddMonoidHom) := isFree_iff.2 fun _ _ _ k => a (Subtype.val_injective.comp k)
  replace b : IsFree G (t.compAddMonoidHom V'.subtype.toAddMonoidHom) := isFree_iff.2 fun _ _ _ k => b (Subtype.val_injective.comp k)
  exact isFree_iff.1 (((a.leads (c ·.1) v).trans (b.leads (c' ·.1) w) (fun _ => rfl) q).isFree (toLex.injective.comp (q.prodMap p)))
    (e := fun k => (⟨_, m' k⟩, ⟨_, m k⟩)) fun _ _ h => inj (congrArg (Prod.map Subtype.val Subtype.val) h)

section
variable {d : ℕ} {W : Source d} {V : Submodule ℚ W.E} {S T : Set (Set W.Term)} {C : Chart W.K W.F V d}

def IsCompanionChart (S : Set (Set W.Term)) (C : Chart W.K W.F V d) (B : W.Piece) : Prop := B.Narrows S ∧ ∃ e : B.V = V, e ▸ B.chart = C

theorem exists_bound [NeZero d] {p : Chart W.K W.F V d → ℕ → Prop} (h : ∀ C, Rate.IsUniform C.variety → ∃ e, p C e) (A : W.Piece) (eq : A.V = V) :
    ∃ e, ∀ S : Set (Set W.Term), S.Countable → ∃ B C, IsCompanionChart S C B ∧ p C e := by
  by_contra! no
  choose S count bad using no
  obtain ⟨B, e, k⟩ := A.exists_same (Set.countable_iUnion count)
  obtain rfl := e.trans eq
  exact (h _ B.uniform).elim fun e => bad e B _ ⟨k.mono (Set.subset_iUnion S e), rfl, rfl⟩

theorem countable_exponents (A : W.Piece) : Countable A.V := have := A.chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)

def cancelled (A : W.Piece) : Set (Set W.Term) := {t | t.Finite ∧ t ⊆ ⋃ (i) (j) (ψ : A.V) (φ : A.V) (χ : A.V),
  (fun p => Source.times (ψ.1 + p.1.1, p.2) (Source.times (W.quotient j φ) (W.quotient j χ))) '' (A.exists_terms.choose i : Set (A.V × Op W.Ω))}

theorem countable_cancelled (A : W.Piece) : (cancelled A).Countable := have := countable_exponents A
  Set.countable_ofPred_finite_subset (by simp only [Set.countable_iUnion_iff]; exact fun _ _ _ _ _ => (Finset.countable_toSet _).image _)

end

variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P}

theorem hasCompanionCharts_of (A : W.Atlas) (n₀ : ℕ) {p e} (h : ∀ n ≥ n₀, ∃ B C, (IsCompanionChart (V := (A.piece n₀).V) (cancelled (A.piece n)) C B ∧ p C e) ∧
    (A.piece (n + 1)).Narrows B.own) : HasCompanionCharts A.model n₀ p := by
  classical
  obtain ⟨U, _, w, zero, back⟩ : ∃ U : Submodule ℚ W.E, Countable U ∧ ∃ w : W.E →ₗ[ℚ] U, (∀ ψ : (A.piece n₀).V, w ψ = 0) ∧
      ∀ n ≥ n₀, ∃ ρ : U →ₗ[ℚ] (A.piece n).V, ∀ ψ : (A.piece n).V, ψ.1 - ρ (w ψ) ∈ (A.piece n₀).V := by
    choose r k using fun V : Submodule ℚ W.E => V.subtype.exists_leftInverse_of_injective V.ker_subtype
    replace k (V) {ψ} (m : ψ ∈ V) : (r V ψ).1 = ψ := congrArg Subtype.val (LinearMap.congr_fun (k V) ⟨ψ, m⟩)
    refine ⟨⨆ n, (A.piece n).V, Set.Countable.to_subtype ?_, r _ ∘ₗ (.id - Submodule.subtype _ ∘ₗ r (A.piece n₀).V), fun ψ => by simp [k _ ψ.2],
      fun n l => ⟨r _ ∘ₗ Submodule.subtype _, fun ψ => ?_⟩⟩
    · exact (Set.countable_iUnion fun n => countable_exponents (A.piece n)).mono (Submodule.coe_iSup_of_directed _ A.mono.directed_le).le
    have m := sub_mem ψ.2 (A.mono l (r _ ψ).2)
    change ψ.1 - r _ (r _ (ψ.1 - r _ ψ)) ∈ _
    rw [k _ (Submodule.mem_iSup_of_mem (p := (A.piece · |>.V)) n m), k _ m, sub_sub_cancel]; exact Subtype.prop _
  have this (n i b) : ∃ p, (∃ p ∈ (A.piece n).exists_terms.choose i, term W.x (p.1.1, p.2) = b) → p ∈ (A.piece n).exists_terms.choose i ∧ term W.x (p.1.1, p.2) = b :=
    (em _).elim (fun ⟨p, h⟩ => ⟨p, fun _ => h⟩) fun (h : ¬∃ p ∈ (A.piece n).exists_terms.choose i, term W.x (p.1.1, p.2) = b) => ⟨0, h.elim⟩
  choose part spec using this
  let S : Grading A.model n₀ := .mk U (fun n => (w ∘ₗ (A.piece n).V.subtype).toAddMonoidHom) (AddMonoidHom.ext zero) (fun n i b => w (part n i b).1) fun j t fix free => by
    have comm (φ s) : Commute (t φ) s := (Apart.of_fixed (fix · φ)).commute
    have both := independent_prod (isFree_iff.1 W.scalars.adjoins.free) free (fun ψ _ => (Apart.of_fixed (W.scalars.scalar · ψ)).commute) comm
    obtain ⟨Δ, old, new⟩ := W.scalars.lift (j := j.comp (emb _ _)) (y := ⟨fun ψ => t (w ψ) * j (W.x ψ), by simp,
        fun _ _ => by simp only [map_add, AddChar.map_add_eq_mul, map_mul]; exact (comm ..).mul_mul_mul_comm ..⟩)
      (fun g ψ => show g • (t (w ψ) * j (W.x ψ)) = t (w ψ) * j (W.x ψ) by rw [smul_mul', fix, ← map_smul j, W.scalars.scalar])
      fun _ _ e inj => both (e := fun k => (w (e k), e k)) fun _ _ h => inj (congrArg Prod.snd h)
    refine ⟨Δ, fun a => W.scalars.adjoins.tower a ▸ old _, fun n ψ => ?_, fun n => ((A.piece n).exists_terms.choose_spec 1 one_pos).mono fun i k b m => ?_⟩
    · rw [(A.piece n).x]; exact (new _).trans (comm ..)
    have e := (spec n i b (k.2 b m)).2
    generalize part n i b = q at e
    rw [← e, ← comm, map_mul, map_mul, old, new]; exact mul_assoc ..
  refine ⟨S, e, fun n l => ?_⟩
  obtain ⟨⟨ρ, back⟩, B, C, ⟨⟨k, eq, same⟩, good⟩, own⟩ := And.intro (back n l) (h n l)
  obtain ⟨x, num, base, narrow⟩ : (∀ ψ, C.x ψ = W.x ψ) ∧ C.numbers = W.numbers.comap (Submodule.subtype _).toAddMonoidHom ∧ C.base = B.chart.base ∧
      ∀ U ∈ C.variety.sections 0, ∃ δ > 0, ∀ t ∈ cancelled (A.piece n), (∀ p ∈ t, p.1 ∈ B.V) → W.Thin δ t → term W.x '' t ∈ U := by
    clear good; revert C eq
    generalize (A.piece n₀).V = V
    rintro _ rfl rfl; exact ⟨B.x, B.numbers, rfl, fun _ => k.sections⟩
  refine ⟨⟨C, AddChar.ext _ _ fun ψ => (x ψ).trans ((A.piece n₀).x ψ).symm, fun q => ?_, ⟨n + 1, by omega, ?_⟩, fun φ j => term W.x (W.quotient j (ρ φ)),
    fun φ => (A.piece n).quot (ρ φ).2, fun φ => tendsto_const_nhds.congr fun j => ?_, fun N u => ?_⟩, good⟩
  · rw [← A.model.vol_eq q]
    exact (C.vol_eq q).trans (.trans (by rw [num, (A.piece n₀).numbers]) ((A.piece n₀).chart.vol_eq q).symm)
  · exact base ▸ (B.tendsto_base (B := A.piece (n + 1)) (f := id) (.id _) (fun _ => rfl) (fun _ i => A.mono (show n₀ ≤ n + 1 by omega) (eq.le i))
      (fun δ p => ⟨δ, p, by simp⟩) (by simpa using own)).congr fun _ => Set.image_id _
  · exact (isUnit_iff_rank.1 ((W.x.val_isUnit _).mul ((Pi.isUnit_iff.1 (Vol.Agree.isUnit (W.𝓚.mono_unit W.𝓢 (ρ φ))) j).map _))).symm
  have := (A.piece n).chart.finite
  obtain ⟨δ, a, narrow⟩ := narrow _ (C.variety.eventually_span u)
  obtain ⟨η, b, outer⟩ := W.exists_thin_times a
  obtain ⟨θ, c, inner⟩ := W.exists_thin_times b
  obtain ⟨r, pos, ε, z, shift⟩ := W.exists_thin_shift _ (A.piece n).chart.polytope (A.piece n).chart.variety.H_nonneg b
  refine ⟨r, pos, ((A.piece n).exists_terms.choose_spec ε z).mono fun i ⟨thin, all⟩ Ψ Φ small => ?_⟩
  filter_upwards [W.eventually_quotients _ ((Ψ.finite_toSet.prod (((A.piece n).chart.finite_base i).prod Φ.finite_toSet)).image
    fun q : (A.piece n).V × W.F × U => ρ (w q.1 + w (part n i q.2.1).1 + q.2.2)) c, W.eventually_quotients _ (Φ.finite_toSet.image fun φ : U => ρ (-φ)) c] with j x y
  have big := (outer (shift Ψ small thin) (inner x y)).subset (Set.sep_subset _ (·.1 ∈ B.V))
  refine narrow _ ⟨big.1, ?_⟩ (fun _ => And.right) big 1 _ (.subset (big.1.image (term W.x)) ?sub) (by simpa only [one_smul, Set.image_id'] using Set.Subset.trans ?sub Submodule.subset_span)
  · rintro _ ⟨⟨_, ⟨ψ, -, _, ⟨q, m, rfl⟩, rfl⟩, _, ⟨_, ⟨φ, -, rfl⟩, _, ⟨χ, -, rfl⟩, rfl⟩, rfl⟩, -⟩
    simp only [Set.mem_iUnion]; exact ⟨i, j, ψ, φ, χ, q, m, rfl⟩
  rintro _ ⟨ψ, a, b, m, φ, c, rfl⟩
  obtain ⟨mem, e⟩ := spec n i b (all b m)
  refine ⟨_, ⟨⟨_, ⟨ψ, a, _, ⟨_, mem, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨(ψ, b, φ), ⟨a, m, c⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨φ, c, rfl⟩, rfl⟩, rfl⟩, rfl⟩, eq.ge ?_⟩, ?_⟩
  · convert back (ψ + (part n i b).1) using 1
    simp only [Source.times, Source.quotient, Prod.map_fst, map_add, map_neg, Submodule.coe_add, Submodule.coe_neg]; abel
  rw [Source.term_times, Source.term_times, (A.piece n).x]
  refine congrArg (ev · * _) (.trans ?_ (congrArg _ e))
  simp only [term, AddChar.map_add_eq_mul, mul_assoc]; rfl

theorem eventually_hasCompanionCharts {ι : Type} [Countable ι] {p : ι → ∀ {V : Submodule ℚ W.E}, Chart W.K W.F V (d + 1) → ℕ → Prop}
    (h : ∀ k {V} (C : Chart W.K W.F (V : Submodule ℚ W.E) (d + 1)), Rate.IsUniform C.variety → ∃ e, p k C e) :
    ∀ᶠ A in W.models, ∀ n₀ k, HasCompanionCharts A.model n₀ (p k) := by
  have this (V k) : ∃ e, ∀ A₀ : W.Piece, A₀.V = V → ∀ A : W.Piece, ∃ B C, IsCompanionChart (V := V) (cancelled A) C B ∧ p k C e := by
    by_cases m : ∃ A₀ : W.Piece, A₀.V = V
    · exact (exists_bound (h k) _ m.choose_spec).imp fun _ k _ _ A => k _ (countable_cancelled A)
    · exact ⟨0, fun _ e => (m ⟨_, e⟩).elim⟩
  choose e bound using this
  have (A : W.Piece) (V k) : ∃ S : Set (Set W.Term), S.Countable ∧ ∀ A₀ : W.Piece, A₀.V = V → ∃ B C, (IsCompanionChart (V := V) (cancelled A) C B ∧ p k C (e V k)) ∧ B.own = S := by
    by_cases m : ∃ A₀ : W.Piece, A₀.V = V
    · obtain ⟨B, C, k⟩ := bound V k _ m.choose_spec A
      exact ⟨_, B.countable_auxSet, fun _ _ => ⟨B, C, k, rfl⟩⟩
    · exact ⟨∅, Set.countable_empty, fun _ e => (m ⟨_, e⟩).elim⟩
  choose S count spec using this
  have := countable_exponents (W := W.toSource)
  refine (Counted.CountableUnitData.eventually (W := W) ⟨fun _ => ∅, ∅, fun A => ⋃ (s : Finset A.V) (k), S A ((Submodule.span ℚ (s : Set A.V)).map A.V.subtype) k, by simp [count]⟩).mono
    fun A obeys n₀ k => hasCompanionCharts_of A n₀ (e := e (A.piece n₀).V k) fun n l => (spec (A.piece n) _ k _ rfl).imp fun B => .imp fun C => .imp_right fun eq =>
      (obeys.later n.lt_succ_self).mono ?_
  have := (A.piece n).chart.finite
  obtain ⟨s, span⟩ := IsNoetherian.noetherian ((A.piece n₀).V.comap (A.piece n).V.subtype)
  exact Set.subset_iUnion₂_of_subset s k (by rw [span, Submodule.map_comap_subtype, inf_of_le_right (A.mono l), eq])

end FormsAsCovers.Summit.Transport
