import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Compositum
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Adjoin

namespace FormsAsCovers.Period.Over

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Grand Grand.Volume FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open Grand.Variety (late)

noncomputable section

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}

theorem exists_eqns (rich : (consts R.curve).Rich) : ∃ e : ℕ × ℕ → Eqn R.curve, ∀ θ θ', Matched R.curve.square θ θ' → ∀ n : ℕ, ∃ j,
    (e j).IsFor (θ - θ') (1 / (n + 1)) ∧ max (e j).degree (e j).swap.degree ≤ max (Rules.mass θ + 4) (Rules.comass θ + 4) := by
  obtain ⟨a, b, m, dense⟩ := exists_dense_matched R.curve.square
  choose e c c' d d' using fun j : ℕ × ℕ => (m j.1).1.null.exists_eqn (m j.1).2.1.null rich (m j.1).2.2.1 (m j.1).2.2.2 (ε := 1 / (j.2 + 1) / 3) (by positivity)
  refine ⟨e, fun θ θ' h n => ?_⟩
  obtain ⟨j, l, l'⟩ := dense h (1 / (n + 1) / 3) (by positivity)
  have i := h.1.integrable; have i' := h.2.1.integrable; have k := (m j).1.integrable; have k' := (m j).2.1.integrable
  have one : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have near := mass_le_add_size i k
  refine ⟨(j, n), Eqn.IsFor.change ⟨c _, c' _⟩ (k.sub k') (i.sub i') ?_, max_le_max ((d _).trans (by linarith)) ((d' _).trans (by linarith))⟩
  have s := size_add_le (i.sub k) (i'.sub k').neg
  rw [show Bands.size (-(θ' - b j)) = Bands.size (θ' - b j) by simp only [Bands.size, Pi.neg_apply, abs_neg],
    show θ - a j + -(θ' - b j) = θ - θ' - (a j - b j) by abel] at s
  linarith

theorem exists_matched {θ} (h : θ ∈ profiles R) : ∃ s, ∀ t : ℝ, |t| ≤ 1 →
    ∃ a b, Matched R.curve.square a b ∧ a - b = t • θ ∧ max (Rules.mass a + 4) (Rules.comass a + 4) ≤ s := by
  obtain ⟨θ, θ', ⟨a, a', m, n⟩, rfl⟩ := h
  refine ⟨max (|Rules.mass θ| + 4) (|Rules.comass θ| + 4), fun t l => ?_⟩
  have le (x : ℝ) : |t| * x + 4 ≤ |x| + 4 := by nlinarith [le_abs_self x, abs_nonneg x, abs_nonneg t]
  obtain p | p := abs_choice t
  · exact ⟨_, _, ⟨a.smul (abs_nonneg t), a'.smul (abs_nonneg t), by simp [m, n]⟩, by rw [p, smul_sub], max_le_max (by simpa using le _) (by simpa using le _)⟩
  · exact ⟨_, _, ⟨a'.smul (abs_nonneg t), a.smul (abs_nonneg t), by simp [m, n]⟩, by rw [p]; module,
      max_le_max (by simpa [m] using le _) (by simpa [n] using le _)⟩

local notation "𝔽" => CoverField.of N

theorem exists_steady (rich : (consts R.curve).Rich) (θ : (ℕ →₀ ℝ) →ₗ[ℝ] Z → ℝ) (mem : ∀ χ, θ χ ∈ profiles R) :
    ∃ e : (ℕ →₀ ℝ) → ℕ → Eqn R.curve, (∀ χ n, (e χ n).IsFor (θ χ) (1 / (n + 1))) ∧ ∀ᶠ p in R.ext.copies,
      (IsUnits (𝔽).sqScaling (𝔽).sqSizes late (fun χ n => (e χ n).matrix p) ∧ ∀ h ∈ (𝔽).sqSizes, ∀ χ,
        h.matrixSizes.Agree (late.toFilter ×ˢ late.toFilter) (fun n => (e χ n.1).matrix p) fun n => (e χ n.2).matrix p) ∧
      ∀ i, ∃ s ≥ 0, ∀ t, |t| ≤ 1 → ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Within late (fun n => (e (.single i t) n).matrix p) s := by
  obtain ⟨e, h⟩ := exists_eqns rich
  have (χ) (n : ℕ) := exists_minimalFor_of_wellFoundedLT (fun j => (e j).IsFor (θ χ) (1 / (n + 1))) (fun j => ⌈max (e j).degree (e j).swap.degree⌉₊) <|
    let ⟨_, _, m, eq⟩ := mem χ; (h _ _ m n).imp fun _ k => eq ▸ k.1
  choose j least using this
  have bound {χ a b} (m : Matched R.curve.square a b) (eq : a - b = θ χ) (n) :
      max (e (j χ n)).degree (e (j χ n)).swap.degree ≤ ⌈max (Rules.mass a + 4) (Rules.comass a + 4)⌉₊ :=
    let ⟨i, k, l⟩ := h a b m n; Nat.ceil_le.1 (((least χ n).le (j := i) (eq ▸ k)).trans (Nat.ceil_mono l))
  have near (χ δ) (q : 0 < δ) : ∀ᶠ n in late, (e (j χ n)).IsFor (θ χ) δ :=
    Nat.hyperfilter_le_atTop ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q).mono fun n => Eqn.IsFor.mono (least χ n).1)
  refine ⟨fun χ n => e (j χ n), (least · · |>.1), (obeys rich e).mono fun p o => ⟨Obeys.isUnits o θ.toAddMonoidHom (j := j) near
    fun χ => let ⟨_, _, m, eq⟩ := mem χ; ⟨_, .of_forall (bound m eq)⟩, fun i => ?_⟩⟩
  obtain ⟨s, k⟩ := exists_matched (mem (.single i 1))
  refine ⟨⌈s⌉₊, Nat.cast_nonneg _, fun t l h m ε pos => ?_⟩
  obtain ⟨⟨a, b, m, eq, l⟩, δ, q, size⟩ := And.intro (k t l) ((o h m).size ε pos)
  rw [← map_smul, Finsupp.smul_single_one] at eq
  exact (near (.single i t) δ q).mono fun n k => h.matrixSizes.mono (size _ _ k) (by grw [bound m eq, l]; linarith) le_rfl

variable {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two}

theorem agree_legs (j) (h) (m : h ∈ F.sqSizes) : h.matrixSizes.Agree late (𝓣.legs j) (𝓣.sqUnits (Pi.single j 1)) := by
  choose D z r a using 𝓣.follows_all h m
  have := Cover.sees_units r a (Pi.single j 1) one_pos
  rw [Fintype.prod_eq_single j fun l ne => by simp [ne, (r l).zero], Pi.single_eq_same, Rat.cast_one, mul_one] at this
  simpa only [Cover.emb_flow_one] using (a j 1 one_pos).agree this

variable (F) in
abbrev toField (B : Shtuka.Base) : SitedFieldEmbedding F.Sq (B.Field L) := CoverField.toPow (G := Shtuka.Kbar L) F.le_closure B.far

theorem toField_legs {B : Shtuka.Base} (x : B.Point L n) {ι : Type} [Finite ι] {X : F.lin.Sub ι} (m : legField L n (F.incl X)) :
    x.emb (Sht.leg₁ L n (F.incl X)) = toField F B (F.leg₁ X) ∧ x.emb (Sht.leg₂ L n (F.incl X)) = toField F B (F.leg₂ X) := by
  have e : (Shtuka.Kbar L).incl (SubField.inclusion (show F.field ≤ (Shtuka.Kbar L).field from F.le_closure) X) = F.incl X :=
    SubField.incl_inclusion ..
  rw [← e] at m ⊢
  exact ⟨(x.emb_leg₁ m).trans (CoverField.toPow_leg₁ ..).symm, (x.emb_leg₂ m).trans (CoverField.toPow_leg₂ ..).symm⟩

variable (two : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (𝓣.x i))

include two in
theorem exists_legs : ∃ (w : ℕ → Auto F.lin) (a b : _), (∀ i, matrixClass (w i) = 𝓣.x i ∧ legField L n (F.incl (w i).1.graph)) ∧
    (𝓖.isUnits.Agrees (anomalyExponent (JointVariety.two n)) a ∧ ∀ i, (a i).1.graph = Sht.leg₁ L n (F.incl (w i).1.graph)) ∧
    𝓖.isUnits.Agrees (anomalyExponent (JointVariety.two n)).exponentFieldMirror b ∧ ∀ i, (b i).1.graph = Sht.leg₂ L n (F.incl (w i).1.graph) := by
  obtain ⟨w, e⟩ : ∃ w : ℕ → Auto F.lin, ∀ i, matrixClass (w i) = 𝓣.x i := ⟨fun i => (𝓣.x i).rep, by simp⟩
  obtain ⟨v, emb, graph⟩ : ∃ v : ℕ → Auto L, (∀ i, InvertibleMatrixClass.emb F.incl (𝓣.x i) = matrixClass (v i)) ∧ ∀ i, F.incl (w i).1.graph = (v i).1.graph :=
    ⟨fun i => Auto.hom F.incl.toHom (w i), fun i => by rw [← e, InvertibleMatrixClass.emb_matrixClass], fun i => (Auto.graph_hom F.incl.toHom (w i)).symm⟩
  rw [show Units.mk0 (2 : Fld n) two_ne_zero = JointVariety.two n from Units.ext (by simp [JointVariety.two]), funext emb] at two
  have m (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (two.1 i)
  obtain ⟨a, p⟩ := JointVariety.agrees_map 𝓖 m two.isUnitOf_first
  obtain ⟨b, q⟩ := JointVariety.agrees_map 𝓖 m two.isUnitOf_second
  refine ⟨w, a, b, ?_⟩
  simp only [graph]
  exact ⟨fun i => ⟨e i, m i⟩, p, q⟩

include two in
theorem shares_two {B : Shtuka.Base} (x : B.Point L n) : ∀ j : Fin 2, ∃ (a : _) (b : ℕ → Auto F.Sq),
    𝓖.isUnits.Agrees (![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror] j) a ∧ (∀ i, matrixClass (b i) = 𝓣.legs j i) ∧
      ∀ i, x.emb (a i).1.graph = toField F B (b i).1.graph := by
  obtain ⟨w, a, b, e, p, q⟩ := exists_legs 𝓖 two
  have leg (σ : SitedFieldEmbedding F.lin F.Sq) : ∃ v : ℕ → Auto F.Sq, (∀ i, matrixClass (v i) = InvertibleMatrixClass.emb σ (𝓣.x i)) ∧ ∀ i, (v i).1.graph = σ (w i).1.graph :=
    ⟨fun i => Auto.hom σ.toHom (w i), fun i => by rw [← (e i).1, InvertibleMatrixClass.emb_matrixClass], fun i => Auto.graph_hom σ.toHom (w i)⟩
  obtain ⟨⟨u, s, g⟩, v, t, k⟩ := And.intro (leg F.leg₁) (leg F.leg₂)
  simp only [Fin.forall_fin_two, CoverField.Two.legs, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨a, u, p.1, s, fun i => by rw [p.2, g, (toField_legs x (e i).2).1]⟩, b, v, q.1, t, fun i => by rw [q.2, k, (toField_legs x (e i).2).2]⟩

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

include two in
theorem exists_total {u : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq} (U cauchy) : ∃ J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..),
    ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), legField L n (F.incl X) →
      J.left (Sht.leg₁ L n (F.incl X)) = J.third (F.leg₁ X) ∧ J.left (Sht.leg₂ L n (F.incl X)) = J.third (F.leg₂ X) := by
  obtain ⟨B, ⟨x, y⟩⟩ := JointVariety.exists_points L n (base n)
  let T : Third 𝓖 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..) x := {
    emb := toField F B
    const A := by
      constructor
      · rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, CoverField.toPow_const _ _ C⟩
      · rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩; exact ⟨C, trivial, (CoverField.toPow_const _ _ C).symm⟩
    flow t X := CoverField.toPow_flow _ _ t X
    sharp := { 𝓜.isSharp_sq 𝓣 with }
    edge j := (Pi.single j 1, 0)
    big := one_pos.trans_eq <| (𝓜.vol_cube 𝓣).symm.trans <| ((𝓜.sqFactor 𝓣).vol_inl U (Lower.isPolytope_cube _)).symm.trans <|
      congrArg _ (Lower.push_cube (AddMonoidHom.inl (Fin 2 → ℚ) (ℕ →₀ ℝ)) fun j : Fin 2 => Pi.single j 1)
    share j := by
      obtain ⟨a, b, p, e, same⟩ := shares_two 𝓖 two x j
      exact ⟨a, b, p, fun h m => by simpa [e] using (agree_legs (𝓣 := 𝓣) j h m).mul (U.agrees_one h m), same⟩
    injective := Prod.mk_right_injective _
    span ψ := ⟨ψ.1, ψ.2, Prod.ext (funext fun j => by fin_cases j <;> simp) (by simp)⟩ }
  exact (T.exists_total 𝓗 y).imp fun J h _ _ X m => (toField_legs x m).imp (h _ _) (h _ _)

theorem main (rich : (consts R.curve).Rich) (𝓜 : (𝔽).Moderate) {𝓣 : (𝔽).Two}
    (two : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb (𝔽).incl (𝓣.x i)) (θ : (ℕ →₀ ℝ) →ₗ[ℝ] Z → ℝ) (mem : ∀ χ, θ χ ∈ profiles R) :
    ∃ e : (ℕ →₀ ℝ) → ℕ → Eqn R.curve, (∀ χ i, (e χ i).IsFor (θ χ) (1 / (i + 1))) ∧ ∀ᶠ p in R.ext.copies, ∃ U cauchy,
      letI 𝓒 := (𝓜.sqFactor 𝓣).adjoin (u := fun χ i => (e χ i).matrix p) U cauchy
      ∃ J : Total 𝓖 𝓗 𝓒 (.inr ..), (∀ ⦃ι : Type⦄ [Finite ι] (X : (𝔽).lin.Sub ι), legField L n ((𝔽).incl X) →
          J.left (Sht.leg₁ L n ((𝔽).incl X)) = J.third ((𝔽).leg₁ X) ∧ J.left (Sht.leg₂ L n ((𝔽).incl X)) = J.third ((𝔽).leg₂ X)) ∧
        ∃ (P : Type) (_ : Meets (2 * frank n - 1) P) (x : P → _),
          Realises x J.numbers {q | ∀ D, IsToric D → 0 ≤ D → IsNull 𝓒.numbers (fun G => D (G.comp (-.inr ..))) → D (extra q.2) = 0} ∧
            Tests.Stage.Exist (Laurent.Op J.k.lin) P := by
  refine (exists_steady rich θ mem).imp fun e => .imp_right (·.mono fun p ⟨⟨U, cauchy⟩, steady⟩ => ⟨U, cauchy,
    (exists_total 𝓖 𝓗 𝓜 two U cauchy).imp fun J legs => ⟨legs, J.exists_places ?_⟩⟩)
  exact fun i => (steady i).imp fun s => .imp_right fun w t l h m => by
    simpa using ((𝓣.isUnits_sq.agrees_one h m).symm.mul (U.agrees_rep (.single i t) h m).symm).within (by simpa using w t l h m)

end

end FormsAsCovers.Period.Over
