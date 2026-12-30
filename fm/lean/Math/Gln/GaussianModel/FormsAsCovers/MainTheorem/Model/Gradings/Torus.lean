import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Square

noncomputable section
namespace FormsAsCovers.Summit.Transport

section
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Line Filter Topology
open Near.Line (pairVal)
open FormsAsCovers.Cover.Model (Independent)

variable {P : Type} [Divisors P] {d n₀ : ℕ} {X : Model P d}

variable (X) in
structure Torus where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  exp (n : ℕ) : X.E n →+ E
  weight (n i : ℕ) : X.F → E
  lift {G : Type} [OpField G] (j : X.F →ₒ G) (t : AddChar E G) : (∀ (g : 𝔖) φ, g • t φ = t φ) → Independent j t → ∃ Δ : X.F →ₒ G,
    (∀ a, Δ (emb X.k X.F a) = j (emb X.k X.F a)) ∧ (∀ n ψ, Δ ((X.chart n).x ψ) = j ((X.chart n).x ψ) * t (exp n ψ)) ∧
      ∀ n, ∀ᶠ i in late, ∀ b ∈ (X.chart n).base i, Δ b = j b * t (weight n i b)

attribute [instance] Torus.group Torus.module Torus.countable

abbrev Torus.line (S : Torus X) : Torus X.line where
  E := S.E
  exp n := (S.exp n).comp (.fst (X.E n) ℚ)
  weight n i := S.weight n i ∘ Function.invFun (emb X.F (rational X.k X.F ℚ).G)
  lift {G} _ (j : (rational X.k X.F ℚ).G →ₒ G) t fix free := by
    let R := rational X.k X.F ℚ
    obtain ⟨T⟩ : Nonempty (Rational X.k X.F S.E) := inferInstance
    obtain ⟨Δ, const, x, base⟩ := S.lift (emb X.F T.G) T.x T.fixed T.independent
    obtain ⟨φ, ψ, a, b, c, e⟩ := (rational X.k X.F ℚ).exists_extend T (.same Δ fun a => (const a).trans (T.const a)) j t fix free
    replace c s : ψ (emb X.F _ s) = φ (Δ s) := c s
    refine ⟨ψ, fun s : X.k => show ψ (emb X.k R.G s) = j (emb X.k R.G s) from ?_, fun n q => show ψ (monomial R _ q) = j (monomial R _ q) * t (S.exp n q.1) from ?_,
      fun n => (base n).mono fun i h => Set.forall_mem_image.2 fun s m =>
        show ψ (emb X.F R.G s) = j (emb X.F R.G s) * t (S.weight n i (Function.invFun (emb X.F R.G) (emb X.F R.G s))) from ?_⟩
    · simp [R, ← Rational.const, c, const, a]
    · simp [R, monomial, c, e, x, a, b, mul_assoc]
    · simp [R, Function.leftInverse_invFun (OpHom.injective _) _, c, h s m, a, b]

def Torus.HasCompanionCharts (T : Torus X) (n₀) (p : Chart X.k X.F (X.E n₀) d → ℕ → Prop) : Prop := ∃ (S : Grading X n₀) (w : T.E →+ S.E) (e : ℕ),
  ((∀ n ψ, w (T.exp n ψ) = S.exp n ψ) ∧ ∀ n i b, w (T.weight n i b) = S.weight n i b) ∧ ∀ n ≥ n₀, ∃ B : S.Companion n, p B.chart e

theorem Torus.HasCompanionCharts.line {T : Torus X} {p : Chart X.line.k X.line.F (X.line.E n₀) (d + 1) → ℕ → Prop} (h : T.HasCompanionCharts n₀ (beforeLine p)) : T.line.HasCompanionCharts n₀ p := by
  obtain ⟨S, w, e, same, h⟩ := h
  refine ⟨S.line, w, e, ⟨fun n ψ => same.1 n ψ.1, fun _ _ _ => same.2 ..⟩, fun n l => ?_⟩
  obtain ⟨B, h⟩ := h n l
  classical
  have v : IsVolume B.chart.variety _ := ⟨fun q => (X.tendsto_riemann q).congr fun m => congrArg (· / (m : ℝ)) <| tsum_congr fun j =>
    ite_congr rfl (fun h => (X.vol_eq (h.slice q).1).trans (B.vol (h.slice q).1).symm) fun _ => rfl, fun q z => by rw [B.vol q, ← X.vol_eq q]; exact (X.isVolume n₀).box q z⟩
  have k := (nonempty_slow (rational X.k X.F ℚ) _ v).map (Sigma.mk _)
  obtain ⟨C, eq⟩ := B.line k.some.2
  exact ⟨C, (congrArg (p · e) eq).mpr (h k)⟩

variable (X) in
def HasTorus : Prop := ∃ T : Torus X, ∀ n r m j, T.HasCompanionCharts n (RaysOnLines r m j)

theorem HasTorus.line : HasTorus X → HasTorus X.line | ⟨T, h⟩ => ⟨T.line, fun n r m j => .line (h n r m (j + 1))⟩

end

open GaussianFoundations.Laurent Grand FormsAsCovers.Graph FormsAsCovers.Powers Filter Topology
open Grand.Variety (late ev od emb Consts)
open FormsAsCovers.Cover.Model (Independent isFree_iff)

variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P}

set_option maxHeartbeats 600000 in
theorem exists_torus (A : W.Atlas) : ∃ T : Torus A.model, ∀ (n₀ : ℕ) {p : Chart W.K W.F (A.piece n₀).V (d + 1) → ℕ → Prop} {e},
    (∀ n ≥ n₀, ∃ B C, (IsCompanionChart (V := (A.piece n₀).V) (cancelled (A.piece n)) C B ∧ p C e) ∧
    (A.piece (n + 1)).Narrows B.own) → T.HasCompanionCharts n₀ p := by
  classical
  obtain ⟨U₀, _, w, keep⟩ : ∃ U : Submodule ℚ W.E, Countable U ∧ ∃ w : W.E →ₗ[ℚ] U, ∀ n (ψ : (A.piece n).V), (w ψ).1 = ψ := by
    obtain ⟨r, k⟩ := (⨆ n, (A.piece n).V).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    exact ⟨_, Set.Countable.to_subtype ((Set.countable_iUnion fun n => countable_exponents (A.piece n)).mono (Submodule.coe_iSup_of_directed _ A.mono.directed_le).le), r,
      fun n ψ => congrArg Subtype.val (LinearMap.congr_fun k ⟨ψ, Submodule.mem_iSup_of_mem (p := (A.piece · |>.V)) n ψ.2⟩)⟩
  have this (n i b) : ∃ p, (∃ p ∈ (A.piece n).exists_terms.choose i, term W.x (p.1.1, p.2) = b) → p ∈ (A.piece n).exists_terms.choose i ∧ term W.x (p.1.1, p.2) = b :=
    (em _).elim (fun ⟨p, h⟩ => ⟨p, fun _ => h⟩) fun (h : ¬∃ p ∈ (A.piece n).exists_terms.choose i, term W.x (p.1.1, p.2) = b) => ⟨0, h.elim⟩
  choose part spec using this
  let T : Torus A.model := .mk U₀ (fun n => (w ∘ₗ (A.piece n).V.subtype).toAddMonoidHom) (fun n i b => w (part n i b).1) fun j t fix free => by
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
  refine ⟨T, fun n₀ p e h => ?_⟩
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
  refine ⟨S, (w ∘ₗ U₀.subtype).toAddMonoidHom, e, ⟨fun n ψ => congrArg w (keep n ψ), fun n i b => congrArg w (keep n (part n i b).1)⟩, fun n l => ?_⟩
  clear T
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

theorem eventually_torus {ι : Type} [Countable ι] {p : ι → ∀ {V : Submodule ℚ W.E}, Chart W.K W.F V (d + 1) → ℕ → Prop}
    (h : ∀ k {V} (C : Chart W.K W.F (V : Submodule ℚ W.E) (d + 1)), Rate.IsUniform C.variety → ∃ e, p k C e) :
    ∀ᶠ A in W.models, ∃ T : Torus A.model, ∀ n₀ k, T.HasCompanionCharts n₀ (p k) := by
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
    fun A obeys => (exists_torus A).imp fun _ has n₀ k => has n₀ (e := e (A.piece n₀).V k) fun n l => (spec (A.piece n) _ k _ rfl).imp fun B => .imp fun C => .imp_right fun eq =>
      (obeys.later n.lt_succ_self).mono ?_
  have := (A.piece n).chart.finite
  obtain ⟨s, span⟩ := IsNoetherian.noetherian ((A.piece n₀).V.comap (A.piece n).V.subtype)
  exact Set.subset_iUnion₂_of_subset s k (by rw [span, Submodule.map_comap_subtype, inf_of_le_right (A.mono l), eq])

variable (W) in
theorem eventually_hasTorus : ∀ᶠ A in W.models, HasTorus A.model :=
  (eventually_torus (p := fun (i : ℕ × ℕ × ℕ) _ A => RaysOnLines i.1 i.2.1 i.2.2 A) fun _ _ A => exists_raysOnLines _ _ _ A).mono fun _ => .imp fun _ h n r m j => h n (r, m, j)

theorem HasTorus.square {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [IsGauss (Fld n)]
    {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} {h : T.HasSquare} {A : T.counted.Atlas} {B : h.counted.Atlas}
    (s : HasTorus B.model) (k : h.Above A B) : HasTorus k.model := by
  obtain ⟨T, s⟩ := s
  let _ := T.group; let _ := T.module; have := T.countable
  refine ⟨{ E := T.E, exp := T.exp, weight := T.weight, lift := T.lift }, fun n r m j => ?_⟩
  obtain ⟨G, w, e, same, all⟩ := s n r m j
  let _ := G.group; let _ := G.module; have := G.countable
  refine ⟨{ E := G.E, exp := G.exp, exp_eq := G.exp_eq, weight := G.weight, lift := G.lift }, w, e, same, fun m l => ?_⟩
  obtain ⟨C, good⟩ := all m l
  exact ⟨⟨C.chart, C.x, fun q => (C.vol q).trans ((B.model.vol_eq q).symm.trans (k.model.vol_eq q)), C.maps, C.unit, C.narrow, C.rank, C.cancel⟩, good⟩

end FormsAsCovers.Summit.Transport
